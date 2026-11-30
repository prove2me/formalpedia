-- Prove2me | Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
-- name    : NRR_EMP_VariableBody_WeightBox
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:14:02.397294+00:00
-- url     : https://prove2.me/theorems/1a693b79-e267-4b78-80d6-95cc70861b82
-- title:
--   Weight Box
-- statement:
--   Definitions and structural lemmas for Weight Box, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/WeightBox.lean

import Mathlib
set_option autoImplicit true
namespace NRR.EMP.VariableBody
abbrev WeightBox (n : ℕ) (M : ℝ) :=
  {w : Fin n → ℝ // ∀ i, |w i| ≤ M}
namespace WeightBox
variable {n : ℕ} {M : ℝ}
theorem setOf_eq_pi :
    {w : Fin n → ℝ | ∀ i, |w i| ≤ M} = Set.pi Set.univ (fun _ : Fin n => Set.Icc (-M) M) := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  exact ⟨fun h i => abs_le.mp (h i), fun h i => abs_le.mpr (h i)⟩
theorem isCompact_setOf : IsCompact {w : Fin n → ℝ | ∀ i, |w i| ≤ M} := by
  rw [setOf_eq_pi]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)
noncomputable instance instCompactSpace : CompactSpace (WeightBox n M) :=
  isCompact_iff_compactSpace.mp isCompact_setOf
def valContinuous (n : ℕ) (M : ℝ) : C(WeightBox n M, Fin n → ℝ) :=
  ⟨fun w => (w : Fin n → ℝ), continuous_subtype_val⟩
end WeightBox
end NRR.EMP.VariableBody


