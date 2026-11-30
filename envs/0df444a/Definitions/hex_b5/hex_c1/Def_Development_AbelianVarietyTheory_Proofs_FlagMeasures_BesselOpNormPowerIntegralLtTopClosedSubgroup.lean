-- Prove2me | Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:48.392541+00:00
-- url     : https://prove2.me/theorems/b5c1fe69-d891-56fd-9bde-99bfa6b26c4a
-- title:
--   Bessel Op Norm Power Integral Lt Top Closed Subgroup
-- statement:
--   Definitions and structural lemmas for Bessel Op Norm Power Integral Lt Top Closed Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselOpNormPowerIntegralLtTopClosedSubgroup.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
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
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.SgGrowth
variable {k r : ℕ}
def nbhdU (k r : ℕ) : Set (Mt k r) := {x | opn (Matrix.of x - 1) < 1 / 4}
def trU (h : Mat k r) : Set (Mt k r) := rmulM h⁻¹ ⁻¹' nbhdU k r
def ballS (S : Set (Mat k r)) (R : ℝ) : Set (Mt k r) := {x | Matrix.of x ∈ S ∧ opn (Matrix.of x) ≤ R}
def Pack (S : Set (Mat k r)) (R : ℝ) (F : Finset (Mat k r)) : Prop :=
  (∀ h ∈ F, h ∈ S ∧ opn h ≤ R) ∧ (F : Set (Mat k r)).PairwiseDisjoint trU
theorem isAddHaarMeasure_volume_Mt : (volume : Measure (Mt k r)).IsAddHaarMeasure := by
  haveI : (volume : Measure (Fin (2 * r + k + 1) → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  exact Measure.pi.isAddHaarMeasure _
attribute [local instance] isAddHaarMeasure_volume_Mt
end GlobalTheory.SgGrowth


