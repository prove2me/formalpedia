-- Prove2me | Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:32:11.288153+00:00
-- url     : https://prove2.me/theorems/0b8d4c81-7d01-577e-bc79-13582b93155d
-- title:
--   Diff Bound
-- statement:
--   Definitions and structural lemmas for Diff Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
namespace CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
def unipBallMat (R : ℝ) : Set (ArchMatrix K n) := {A | ‖A - 1‖ ≤ R ∧ (A - 1) * (A - 1) = 0}
def unipBall (R : ℝ) : Set (ArchUnits K n) :=
  (Units.val : ArchUnits K n → ArchMatrix K n) ⁻¹' unipBallMat R
section Diff
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure] {β : ArchMatrix K n → ℝ}
end Diff
end CuspidalSpectrum
end
end GroundTheory.Automorphic


