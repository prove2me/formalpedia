-- Prove2me | solution 1 for MindUploadingTheory.fair_memory_dynamics_converge
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T06:17:46.406147+00:00
-- url     : https://prove2.me/submissions/1dc6f90e-6b21-426d-9261-4d8d5d8149d7

import Definitions.hex_1d.hex_cd.Def_MUT_AssociativeMemory
import Mathlib.Tactic
open scoped BigOperators
open MindUploadingTheory

namespace P2MMem

lemma energy_diff {n : ℕ} (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    memoryEnergy W theta (Function.update x i b) - memoryEnergy W theta x
      = -(memorySpin b - memorySpin (x i)) * memoryField W theta x i := by
  set s : Fin n → ℝ := fun j => memorySpin (x j) with hs
  set d : ℝ := memorySpin b - memorySpin (x i) with hd
  have hσ : ∀ a, memorySpin (Function.update x i b a) = s a + d * (if a = i then 1 else 0) := by
    intro a
    by_cases h : a = i
    · subst h; simp [hs, hd]
    · simp [hs, Function.update_of_ne h, h]
  unfold memoryEnergy memoryField
  simp only [hσ]
  have e1 : ∀ a b' : Fin n, W a b' * (s a + d * (if a = i then 1 else 0)) *
      (s b' + d * (if b' = i then 1 else 0)) =
      W a b' * s a * s b' + d * (W a b' * s b' * (if a = i then 1 else 0))
      + d * (W a b' * s a * (if b' = i then 1 else 0))
      + d^2 * (W a b' * (if a = i then 1 else 0) * (if b' = i then 1 else 0)) := by
    intro a b'; ring
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have t1 : ∑ a, ∑ b', W a b' * s b' * (if a = i then 1 else 0) = ∑ b', W i b' * s b' := by
    simp [Finset.sum_ite_eq']
  have t2 : ∑ a, ∑ b', W a b' * s a * (if b' = i then 1 else 0) = ∑ a, W a i * s a := by
    simp [Finset.sum_ite_eq']
  have t3 : ∑ a, ∑ b', W a b' * (if a = i then 1 else 0) * (if b' = i then 1 else 0) = W i i := by
    simp [Finset.sum_ite_eq']
  have t4 : ∑ a, theta a * (s a + d * (if a = i then 1 else 0)) =
      ∑ a, theta a * s a + d * theta i := by
    simp [mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', mul_comm, mul_left_comm]
  have t5 : ∑ a, W a i * s a = ∑ a, W i a * s a := by
    exact Finset.sum_congr rfl fun a _ => by rw [hW a i]
  rw [t1, t2, t3, t4, t5, hdiag i]
  simp only [hs]
  ring


lemma energy_update_le {n : ℕ} (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (x : Fin n → Bool) (i : Fin n) :
    memoryEnergy W theta (memoryUpdate W theta i x) ≤ memoryEnergy W theta x ∧
    (memoryUpdate W theta i x ≠ x →
      memoryEnergy W theta (memoryUpdate W theta i x) < memoryEnergy W theta x) := by
  unfold memoryUpdate
  set f := memoryField W theta x i with hf
  have hd := energy_diff W theta hW hdiag x i
  by_cases h1 : 0 < f
  · simp only [h1, if_true]
    have := hd true
    cases hx : x i
    · simp [hx, memorySpin] at this
      have h2 : memoryEnergy W theta (Function.update x i true) - memoryEnergy W theta x = -2 * f := by
        rw [this]; ring
      refine ⟨by linarith, fun _ => by linarith⟩
    · have : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
      rw [this]; exact ⟨le_refl _, fun h => absurd rfl h⟩
  · by_cases h2 : f < 0
    · simp only [h1, h2, if_false, if_true]
      have := hd false
      cases hx : x i
      · have : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
        rw [this]; exact ⟨le_refl _, fun h => absurd rfl h⟩
      · simp [hx, memorySpin] at this
        have h3 : memoryEnergy W theta (Function.update x i false) - memoryEnergy W theta x = 2 * f := by
          rw [this]; ring
        refine ⟨by linarith, fun _ => by linarith⟩
    · simp only [h1, h2, if_false]
      rw [Function.update_eq_self]
      exact ⟨le_refl _, fun h => absurd rfl h⟩

end P2MMem

theorem solution (n : ℕ)
    (W : Fin n → Fin n → ℝ) (theta : Fin n → ℝ)
    (hW : ∀ i j, W i j = W j i) (hdiag : ∀ i, W i i = 0)
    (schedule : ℕ → Fin n)
    (hfair : ∀ i t, ∃ s, t ≤ s ∧ schedule s = i)
    (x0 : Fin n → Bool) :
    ∃ N : ℕ,
      (∀ t, N ≤ t → memoryRun W theta schedule x0 t = memoryRun W theta schedule x0 N) ∧
      (∀ i, memoryUpdate W theta i (memoryRun W theta schedule x0 N) =
        memoryRun W theta schedule x0 N) := by
  set r := memoryRun W theta schedule x0 with hr
  set E : ℕ → ℝ := fun t => memoryEnergy W theta (r t) with hE
  have hstep : ∀ t, r (t+1) = memoryUpdate W theta (schedule t) (r t) := fun t => rfl
  have hmono : ∀ t, E (t+1) ≤ E t := fun t => by
    simp only [hE, hstep]; exact (P2MMem.energy_update_le W theta hW hdiag _ _).1
  have hanti : Antitone E := antitone_nat_of_succ_le hmono
  -- finitely many possible energies
  have hfin : (Set.range E).Finite := by
    have : Set.range E ⊆ Set.range (memoryEnergy W theta) := by
      rintro _ ⟨t, rfl⟩; exact ⟨r t, rfl⟩
    exact (Set.finite_range _).subset this
  obtain ⟨_, ⟨N, rfl⟩, hmin⟩ := Set.exists_min_image (Set.range E) id hfin ⟨E 0, 0, rfl⟩
  have hconst : ∀ t, N ≤ t → E t = E N := fun t ht =>
    le_antisymm (hanti ht) (hmin (E t) ⟨t, rfl⟩)
  have hfixed : ∀ t, N ≤ t → r (t+1) = r t := by
    intro t ht
    by_contra hne
    rw [hstep] at hne
    have hlt := (P2MMem.energy_update_le W theta hW hdiag (r t) (schedule t)).2 hne
    have h1 : E (t+1) < E t := by simp only [hE, hstep]; exact hlt
    have h2 := hconst t ht
    have h3 := hconst (t+1) (by omega)
    linarith
  have hrun : ∀ t, N ≤ t → r t = r N := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => rw [hfixed t ht, ih]
  refine ⟨N, hrun, fun i => ?_⟩
  obtain ⟨s, hs, hsi⟩ := hfair i N
  have h := hfixed s hs
  rw [hstep, hsi, hrun s hs] at h
  exact h

