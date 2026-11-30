-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.det_add_smul_eventually
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T22:07:02.304013+00:00
-- url     : https://prove2.me/submissions/411b5156-0adf-46df-92c5-73ad236e5ae0

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

open Matrix
open Filter
open Topology

set_option autoImplicit false

theorem solution {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), (A + x • (1 : Matrix (Fin k) (Fin k) ℂ)).det ≠ 0 := by
  classical
  let s : Set ℂ := {y : ℂ | (1 + y • A).det = 0}
  have hs : s.Finite := by
    let D : ℕ → (ℂ → ℂ) → Prop :=
      Nat.rec (motive := fun _ => (ℂ → ℂ) → Prop)
        (fun f => ∀ x, f x = 0)
        (fun _ P f => ∀ a : ℂ, ∃ g : ℂ → ℂ, P g ∧ ∀ x, f x - f a = (x - a) * g x)
    have dz (n : ℕ) : D n (fun _ => 0) := by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun a => ⟨fun _ => 0, ih, fun x => by simp⟩
    have dup (n : ℕ) (f : ℂ → ℂ) (hf : D n f) : D (n + 1) f := by
      induction n generalizing f with
      | zero =>
        intro a
        exact ⟨fun _ => 0, dz 0, fun x => by simp [hf x, hf a]⟩
      | succ n ih =>
        intro a
        obtain ⟨g, hg, e⟩ := hf a
        exact ⟨g, ih g hg, e⟩
    have dlin (n : ℕ) (b c : ℂ) (f g : ℂ → ℂ) (hf : D n f) (hg : D n g) :
        D n (fun x => b * f x + c * g x) := by
      induction n generalizing f g with
      | zero =>
        intro x
        simp [hf x, hg x]
      | succ n ih =>
        intro a
        obtain ⟨u, hu, eu⟩ := hf a
        obtain ⟨v, hv, ev⟩ := hg a
        refine ⟨fun x => b * u x + c * v x, ih u v hu hv, fun x => ?_⟩
        calc
          _ = b * (f x - f a) + c * (g x - g a) := by ring
          _ = _ := by rw [eu x, ev x]; ring
    have daff (n : ℕ) (f : ℂ → ℂ) (hf : D n f) (b c : ℂ) :
        D (n + 1) (fun x => (b + x * c) * f x) := by
      intro a
      obtain ⟨g, hg, e⟩ := dup n f hf a
      refine ⟨fun x => (b + a * c) * g x + c * f x, dlin n (b + a * c) c g f hg hf, fun x => ?_⟩
      calc
        _ = (b + a * c) * (f x - f a) + c * f x * (x - a) := by ring
        _ = _ := by rw [e x]; ring
    have dprod (b c : Fin k → ℂ) (u : Finset (Fin k)) :
        D (u.card + 1) (fun x => u.prod (fun i => b i + x * c i)) := by
      induction u using Finset.induction_on with
      | empty =>
        simp only [Finset.card_empty, Finset.prod_empty]
        exact fun a => ⟨fun _ => 0, dz 0, fun x => by simp⟩
      | @insert i u hi ih =>
        simpa [hi] using (daff (u.card + 1) (fun x => u.prod (fun j => b j + x * c j)) ih (b i) (c i))
    have dsum {ι : Type} (n : ℕ) (u : Finset ι) (f : ι → ℂ → ℂ) (hf : ∀ i, D n (f i)) :
        D n (fun x => u.sum (fun i => f i x)) := by
      induction u using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using dz n
      | @insert i u hi ih =>
        simpa [hi] using (dlin n 1 1 (f i) (fun x => u.sum (fun j => f j x)) (hf i) ih)
    have dscale (n : ℕ) (c : ℂ) (f : ℂ → ℂ) (hf : D n f) : D n (fun x => c * f x) := by
      simpa only [zero_mul, add_zero] using (dlin n c 0 f (fun _ => 0) hf (dz n))
    let N : ℕ := (Finset.univ : Finset (Fin k)).card + 1
    have hd : D N (fun x => (1 + x • A).det) := by
      let F (σ : Equiv.Perm (Fin k)) (x : ℂ) : ℂ :=
        (Finset.univ : Finset (Fin k)).prod (fun i => (1 : Matrix (Fin k) (Fin k) ℂ) (σ i) i + x * A (σ i) i)
      have hF (σ : Equiv.Perm (Fin k)) : D N (fun x => Equiv.Perm.sign σ • F σ x) := by
        have hp : D N (F σ) :=
          dprod (fun i => (1 : Matrix (Fin k) (Fin k) ℂ) (σ i) i) (fun i => A (σ i) i) Finset.univ
        first
        | simpa only [Units.smul_def, zsmul_eq_mul] using
            (dscale N (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) (F σ) hp)
        | simpa only [smul_mul_assoc, one_mul] using
            (dscale N (Equiv.Perm.sign σ • (1 : ℂ)) (F σ) hp)
        | change D N (fun x => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • F σ x)
          simpa only [zsmul_eq_mul] using (dscale N (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) (F σ) hp)
      simpa only [F, Matrix.det_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        (dsum N (Finset.univ : Finset (Equiv.Perm (Fin k))) (fun σ x => Equiv.Perm.sign σ • F σ x) hF)
    have dfin (n : ℕ) (f : ℂ → ℂ) (hf : D n f) (hne : ∃ y, f y ≠ 0) :
        Set.Finite {x : ℂ | f x = 0} := by
      induction n generalizing f with
      | zero =>
        obtain ⟨y, hy⟩ := hne
        exact (hy (hf y)).elim
      | succ n ih =>
        by_cases hz : ∃ z, f z = 0
        · obtain ⟨z, hz⟩ := hz
          obtain ⟨g, hg, e⟩ := hf z
          have he (x : ℂ) : f x = (x - z) * g x := by simpa only [hz, sub_zero] using e x
          obtain ⟨y, hy⟩ := hne
          have hgy : g y ≠ 0 := by
            intro h
            exact hy (by rw [he y, h, mul_zero])
          refine ((ih g hg ⟨y, hgy⟩).insert z).subset ?_
          intro x hx
          change f x = 0 at hx
          rw [he x] at hx
          rcases mul_eq_zero.mp hx with h | h
          · exact Or.inl (sub_eq_zero.mp h)
          · exact Or.inr h
        · refine Set.finite_empty.subset ?_
          intro x hx
          exact (hz ⟨x, hx⟩).elim
    exact dfin N (fun x : ℂ => (1 + x • A).det) hd ⟨0, by simp⟩
  let t : Set ℂ := {x : ℂ | x ∈ (fun z : ℂ => z⁻¹) '' s ∧ x ≠ 0}
  have ht : t.Finite := by
    apply (hs.image (fun z : ℂ => z⁻¹)).subset
    intro x hx
    exact hx.1
  have hn : tᶜ ∈ 𝓝[≠] (0 : ℂ) := by
    apply mem_nhdsWithin_of_mem_nhds
    exact ht.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  filter_upwards [hn, self_mem_nhdsWithin] with x hxt hx
  change x ≠ 0 at hx
  have hdet : (1 + x⁻¹ • A).det ≠ 0 := by
    intro h
    exact hxt ⟨⟨x⁻¹, h, inv_inv x⟩, hx⟩
  have he : A + x • (1 : Matrix (Fin k) (Fin k) ℂ) = x • (1 + x⁻¹ • A) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hx, one_smul]
    exact add_comm _ _
  rw [he, Matrix.det_smul]
  first
  | exact mul_ne_zero (pow_ne_zero _ hx) hdet
  | exact mul_ne_zero hdet (pow_ne_zero _ hx)
