-- Prove2me | solution 1 for GlobalTheory.IotaLocGlob.bcP_osmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:40:50.668199+00:00
-- url     : https://prove2.me/submissions/beabe601-9d99-4b51-9925-433a5a79243c

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_c0.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIota
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_07.hex_41.Def_Development_AbelianVarietyTheory_Counterexamples_TransversalityLocal_FramePairFixatorUnitaryAndFixesFrame
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGlobalCongruenceLatticeTypedPlace
import Theorems.hex_b8.hex_6e.Thm_Formalism_L2_SG_Pf_LocalDenominators_oE_smul
import Theorems.hex_25.hex_45.Thm_P2M_Formalism_L2_SG_Pf_LocalDenominators_baseChange_smul__61787e781e93


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IotaLocGlob
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
variable {D : D7}
namespace GlobalTheory.IotaLocGlob
theorem _root_.solution (p : PlF D) (a : 𝓞 D.host.E) (y : (VS D).V) :
    baseChange₂ D p (a • y) = (D.s.atP p).ιE (a : D.host.E) • baseChange₂ D p y := by
  rw [Formalism.L2.SG.Pf.LocalDenominators.oE_smul, Formalism.L2.SG.Pf.LocalDenominators.baseChange_smul₂]
end GlobalTheory.IotaLocGlob
