-- Prove2me | Definitions.hex_60.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_UmatUpper
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_UmatUpper
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:45:56.77948+00:00
-- url     : https://prove2.me/theorems/6064ba5e-e5c2-5ce3-8820-fde9a24fcb92
-- title:
--   Umat Upper
-- statement:
--   Definitions and structural lemmas for Umat Upper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/MomentEntryBounds/UnitaryConeEstimates/UmatUpper.lean

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
def umat (x : Fin N → Fin N → ℕ × ℕ) : Matrix (Fin N) (Fin N) GaussianInt :=
  fun i j => if i = j then 1 else if i < j then ⟨(x i j).1, (x i j).2⟩ else 0
theorem umat_upper (x : Fin N → Fin N → ℕ × ℕ) : (umat x).BlockTriangular id := by
  intro i j hij
  have hij' : j < i := hij
  have h1 : i ≠ j := (ne_of_lt hij').symm
  have h2 : ¬ i < j := not_lt.mpr hij'.le
  simp [umat, h1, h2]
theorem umat_det (x : Fin N → Fin N → ℕ × ℕ) : (umat x).det = 1 := by
  rw [Matrix.det_of_upperTriangular (umat_upper x)]
  simp [umat]
def uel (x : Fin N → Fin N → ℕ × ℕ) : SpecialLinearGroup (Fin N) GaussianInt := ⟨umat x, umat_det x⟩
end PositivityTheory.KB.MomentRationality.Cz.Pk
end


