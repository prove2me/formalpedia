-- Prove2me | solution 1 for TransvCZAlmostGood.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:48:07.47107+00:00
-- url     : https://prove2.me/submissions/b87ae104-ef56-4485-b1fc-35bb446453ca

import Mathlib
import Definitions.hex_d0.hex_06.Def_TransvCZAlmostGood_RSGrid

open TransvCZAlmostGood
open RandProdExp.TwoSided

namespace P2M_31fb116e

variable {F : Type} [Field F]

theorem diagMap_apply {n : ℕ} (lam : Fin n → F) (v : Fin n → F) (a : Fin n) :
    diagMap lam v a = lam a * v a := by
  simp [diagMap]

/-- Restricting a coordinatewise-scaled grid word to a line. -/
theorem restrictLine_scale {t n : ℕ} (κ : Fin t → Fin n → F) (w : (Fin t → Fin n) → F)
    (i : Fin t) (x : Fin t → Fin n) :
    restrictLine (fun y => (∏ j, κ j (y j)) * w y) i x =
      (∏ j ∈ Finset.univ.erase i, κ j (x j)) • diagMap (κ i) (restrictLine w i x) := by
  funext s
  simp only [restrictLine, Pi.smul_apply, smul_eq_mul, diagMap_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h : ∏ j ∈ Finset.univ.erase i, κ j (Function.update x i s j) =
      ∏ j ∈ Finset.univ.erase i, κ j (x j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h, Function.update_self]
  ring

/-- Transfer of extendability along coordinatewise scalings. -/
theorem transfer {t n : ℕ} (C C' : Fin t → Submodule F (Fin n → F)) (μ μ' : Fin t → Fin n → F)
    (hμ : ∀ i a, μ' i a * μ i a = 1)
    (H1 : ∀ i v, v ∈ C' i → diagMap (μ i) v ∈ C i)
    (H2 : ∀ i v, v ∈ C i → diagMap (μ' i) v ∈ C' i)
    (M : Set (Fin t → Fin n)) :
    Extendable M C → Extendable M C' := by
  intro hE f' hf'
  set f : (Fin t → Fin n) → F := fun y => (∏ j, μ j (y j)) * f' y with hfdef
  have hf : f ∈ localWords M C := by
    refine ⟨fun y hy => ?_, fun i x hx => ?_⟩
    · simp [hfdef, hf'.1 y hy]
    · rw [hfdef, restrictLine_scale]
      exact (C i).smul_mem _ (H1 i _ (hf'.2 i x hx))
  obtain ⟨c, hc, hcf⟩ := hE f hf
  refine ⟨fun y => (∏ j, μ' j (y j)) * c y, ?_, ?_⟩
  · rw [tensorCode, Submodule.mem_iInf]
    intro i x
    rw [restrictLine_scale]
    have hci : c ∈ axisCode (C i) i := (Submodule.mem_iInf _).1 hc i
    exact (C' i).smul_mem _ (H2 i _ (hci x))
  · intro y hy
    simp only
    rw [hcf y hy, hfdef]
    simp only
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    simp [hμ]

end P2M_31fb116e

open P2M_31fb116e in
theorem solution {F : Type} [Field F] [Fintype F] [CharP F 2] (t n : ℕ)
    (C : Fin t → Submodule F (Fin n → F)) (lam : Fin t → Fin n → F) (hlam : ∀ i a, lam i a ≠ 0)
    (M : Set (Fin t → Fin n)) :
    Extendable M C ↔ Extendable M (fun i => (C i).map (diagMap (lam i))) := by
  have F1 : ∀ i v, v ∈ C i → diagMap (lam i) v ∈ (C i).map (diagMap (lam i)) :=
    fun i v hv => Submodule.mem_map_of_mem hv
  have F2 : ∀ i v, v ∈ (C i).map (diagMap (lam i)) →
      diagMap (fun a => (lam i a)⁻¹) v ∈ C i := by
    intro i v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    have : diagMap (fun a => (lam i a)⁻¹) (diagMap (lam i) u) = u := by
      funext a
      rw [diagMap_apply, diagMap_apply, ← mul_assoc, inv_mul_cancel₀ (hlam i a), one_mul]
    rw [this]
    exact hu
  constructor
  · exact transfer C _ (fun i a => (lam i a)⁻¹) lam
      (fun i a => mul_inv_cancel₀ (hlam i a)) F2 F1 M
  · exact transfer _ C lam (fun i a => (lam i a)⁻¹)
      (fun i a => inv_mul_cancel₀ (hlam i a)) F1 F2 M
