-- Prove2me | Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
-- name    : Nikodym_MultiQuadratic_Kummer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:51:24.428734+00:00
-- url     : https://prove2.me/theorems/8afd93a6-3ff7-50c9-b7f1-d508b3ccc31e
-- title:
--   Kummer
-- statement:
--   Definitions and structural lemmas for Kummer, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean

import Mathlib
set_option autoImplicit true
open Finset
namespace Nikodym.MultiQuad
noncomputable def sqrtProd (T : Finset ℕ) : ℝ := Real.sqrt (∏ x ∈ T, (x : ℝ))
noncomputable def radSpan (s : Finset ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ (sqrtProd '' (s.powerset : Set (Finset ℕ)))
structure Admissible (s : Finset ℕ) : Prop where
  one_lt : ∀ a ∈ s, 1 < a
  squarefree : ∀ a ∈ s, Squarefree a
  coprime : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime a b
theorem sqrtProd_empty : sqrtProd ∅ = 1 := by simp [sqrtProd]
theorem sqrtProd_mul (S T : Finset ℕ) :
    sqrtProd S * sqrtProd T =
      (∏ x ∈ S ∩ T, (x : ℝ)) * sqrtProd ((S ∪ T) \ (S ∩ T)) := by
  have hnn : ∀ U : Finset ℕ, 0 ≤ ∏ x ∈ U, (x : ℝ) := fun U ↦
    prod_nonneg fun x _ ↦ Nat.cast_nonneg x
  rw [sqrtProd, sqrtProd, sqrtProd, ← Real.sqrt_mul (hnn S)]
  have : (∏ x ∈ S, (x : ℝ)) * ∏ x ∈ T, (x : ℝ) =
      (∏ x ∈ S ∩ T, (x : ℝ)) ^ 2 * ∏ x ∈ (S ∪ T) \ (S ∩ T), (x : ℝ) := by
    rw [← prod_union_inter, ← prod_sdiff (inter_subset_union (s := S) (t := T)), sq]
    ring
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hnn _)]
theorem sqrtProd_mem_radSpan {s T : Finset ℕ} (hT : T ⊆ s) : sqrtProd T ∈ radSpan s :=
  Submodule.subset_span ⟨T, by simpa using hT, rfl⟩
theorem one_mem_radSpan (s : Finset ℕ) : (1 : ℝ) ∈ radSpan s :=
  sqrtProd_empty ▸ sqrtProd_mem_radSpan (empty_subset s)
theorem ratCast_mul_mem_radSpan {s : Finset ℕ} (q : ℚ) {x : ℝ} (hx : x ∈ radSpan s) :
    (q : ℝ) * x ∈ radSpan s := by
  have := (radSpan s).smul_mem q hx
  simpa [Rat.smul_def] using this
theorem mul_mem_radSpan {s : Finset ℕ} {x y : ℝ} (hx : x ∈ radSpan s) (hy : y ∈ radSpan s) :
    x * y ∈ radSpan s := by
  have hle : radSpan s * radSpan s ≤ radSpan s := by
    rw [radSpan, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨S, hS, rfl⟩, _, ⟨T, hT, rfl⟩, rfl⟩
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hT
    change sqrtProd S * sqrtProd T ∈ radSpan s
    rw [sqrtProd_mul]
    have hU : (S ∪ T) \ (S ∩ T) ⊆ s := (sdiff_subset).trans (union_subset hS hT)
    have := ratCast_mul_mem_radSpan (∏ x ∈ S ∩ T, (x : ℚ)) (sqrtProd_mem_radSpan hU)
    simpa using this
  exact hle (Submodule.mul_mem_mul hx hy)
noncomputable def radSubalgebra (s : Finset ℕ) : Subalgebra ℚ ℝ :=
  (radSpan s).toSubalgebra (one_mem_radSpan s) fun _ _ hx hy ↦ mul_mem_radSpan hx hy
section FinIndexed
variable {m : ℕ} {r : Fin m → ℕ}
end FinIndexed
end Nikodym.MultiQuad


