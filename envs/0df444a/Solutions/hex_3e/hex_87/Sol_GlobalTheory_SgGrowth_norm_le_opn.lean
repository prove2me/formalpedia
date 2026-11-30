-- Prove2me | solution 1 for GlobalTheory.SgGrowth.norm_le_opn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:28:59.611033+00:00
-- url     : https://prove2.me/submissions/b7e149e2-214a-4b77-81f8-1148882f9ea8

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
import Theorems.hex_85.hex_33.Thm_GlobalTheory_SgInf_opn_nonneg
import Theorems.hex_b7.hex_c8.Thm_GlobalTheory_T_besselModelUnitaryGroup_opNorm_properties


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
open GlobalTheory GlobalTheory.SgGrowth
variable {k r : ℕ}
namespace GlobalTheory.SgGrowth
theorem _root_.solution (x : Mt k r) : ‖x‖ ≤ opn (Matrix.of x) := by
  have h := (GlobalTheory.T.besselModelUnitaryGroup_opNorm_properties k r).2.2.2.1
  exact (pi_norm_le_iff_of_nonneg (opn_nonneg _)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (opn_nonneg _)).2 fun j => h _ i j
end GlobalTheory.SgGrowth
