-- Prove2me | solution 1 for PI.AmpRootHaarW.lm_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:14.508915+00:00
-- url     : https://prove2.me/submissions/3a7cf4bb-1212-4646-82d1-96ce97bef241

import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
import Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
import Theorems.hex_0e.hex_51.Thm_PI_AmpRootHaarW_gS_dep
import Theorems.hex_f5.hex_44.Thm_PI_AmpRootHaarW_continuous_gS
import Theorems.hex_1e.hex_10.Thm_PI_AmpRootCommon_Tri_triShear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
namespace PI.AmpRootHaarW
theorem _root_.solution (p : Point ℂ (r + 1)) (s' : rootPat p → ℂ) :
    MeasurePreserving (fun (v : rootPat p → ℂ) q => v q + gS p s' q v) volume volume :=
  PI.AmpRootCommon.Tri.triShear (rootPat p) (rk (rootPat p)) (gS p s') (fun q => (continuous_gS p s' q).measurable)
    (fun q v w h => gS_dep p s' q v w h)
end PI.AmpRootHaarW
