-- Prove2me | Definitions.hex_ab.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBessel
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsFolnerSequenceBessel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T03:44:15.545465+00:00
-- url     : https://prove2.me/theorems/ab056ba6-5588-56b3-b7b7-d9ee9acff574
-- title:
--   Exists Is Folner Sequence Bessel
-- statement:
--   Definitions and structural lemmas for Exists Is Folner Sequence Bessel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsFolnerSequenceBessel.lean

import Mathlib
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_a7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotentStatement
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_66.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselUnitaryHaarUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
namespace GlobalTheory.SgInf.FolnerSets
variable {k r : ℕ}
def sn (a : Mat k r) : ℝ := @norm (Mt k r) _ a
def dd (k r : ℕ) : ℝ := ((2 * r + k + 1 : ℕ) : ℝ)
def cj (a b : Mat k r) (hab : a * b = 1) (hba : b * a = 1) : Mt k r ≃ₜ Mt k r where
  toFun x := b * Matrix.of x * a
  invFun x := a * Matrix.of x * b
  left_inv x := by
    show a * (b * Matrix.of x * a) * b = Matrix.of x
    rw [← mul_assoc, ← mul_assoc, hab, one_mul, mul_assoc, hab, mul_one]
  right_inv x := by
    show b * (a * Matrix.of x * b) * a = Matrix.of x
    rw [← mul_assoc, ← mul_assoc, hba, one_mul, mul_assoc, hba, mul_one]
  continuous_toFun := (continuous_const.matrix_mul (continuous_id (X := Mat k r))).matrix_mul continuous_const
  continuous_invFun := (continuous_const.matrix_mul (continuous_id (X := Mat k r))).matrix_mul continuous_const
def AA (S H : Set (Mat k r)) (t : ℝ) : Set (Mt k r) :=
  {x | Matrix.of x ∈ S} ∩ {x | ∃ h ∈ H, sn (h * Matrix.of x) < t}
end GlobalTheory.SgInf.FolnerSets


