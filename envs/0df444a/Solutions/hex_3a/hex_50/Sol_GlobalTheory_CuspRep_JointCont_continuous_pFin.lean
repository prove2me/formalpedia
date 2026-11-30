-- Prove2me | solution 1 for GlobalTheory.CuspRep.JointCont.continuous_pFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:19:40.16514+00:00
-- url     : https://prove2.me/submissions/34a80698-817e-4617-aa50-ad948f147a84

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_c0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartUnipotentFderivContinuousOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.JointCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.CuspRep.JointCont
theorem _root_.solution : Continuous (pFin E) := continuous_snd
end GlobalTheory.CuspRep.JointCont
