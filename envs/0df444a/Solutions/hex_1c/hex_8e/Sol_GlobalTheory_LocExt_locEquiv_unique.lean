-- Prove2me | solution 1 for GlobalTheory.LocExt.locEquiv_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:42:23.548157+00:00
-- url     : https://prove2.me/submissions/842004ae-fd68-4588-8f26-148226f964ea

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Theorems.hex_86.hex_9f.Thm_GlobalTheory_LocExt_locEquiv_ext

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
open GlobalTheory GlobalTheory.LocExt
variable {D : D7}
namespace GlobalTheory.LocExt
theorem _root_.solution (p : PlF D) (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (g' : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p) (h : Ext p γ g') : g' = locEquiv p γ := by
  apply LinearEquiv.toLinearMap_injective
  exact ext_bcP p fun x => by
    show g' (baseChange₂ D p x) = locEquiv p γ (baseChange₂ D p x)
    rw [h x, locEquiv_ext p γ x]
end GlobalTheory.LocExt
