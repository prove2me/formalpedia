-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.killR_of_stepProps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:13:18.74316+00:00
-- url     : https://prove2.me/submissions/01fb6427-8d62-4a17-ae86-db7a0ce133a0

import Definitions.hex_b6.hex_2b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SplitROfSteps
import Definitions.hex_ca.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_FontExAll
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Theorems.hex_9b.hex_4a.Thm_Formalism_MainNotions_N_Ln34_killR_of_steps
import Theorems.hex_52.hex_7a.Thm_Formalism_MainNotions_N_Ln34_splitR_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hd : DvdStep) (hq : QuotStep) (hn : NormStep) (h9 : DeltaInvariantUniformizer)
    (he : ExtStep) (hw : WStep) (hk : KerLamStep) (hl : NinLamStep) (hg : GradNStep)
    (hf : FrobPiNStep) (hγ : GamPiStep) (ho : OneGenStep) (hu : UnivStep) :
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (CA CB CK : ℝ), FontExAll D HW F → Adm1 D HW F Cm CA CB CK → killR D :=
  fun D HW F Cm CA CB CK hFont hA =>
    killR_of_steps D HW hd (hq D hA.2.2.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2.2.2.1) (hn D)
      (h9 D HW F Cm hA.1)
      (splitR_of_steps D HW F hA.2.1 hA.2.2.2.2.1 (he D HW F Cm CA CB CK hA) (hw D HW F Cm CA CB CK hA)
        (hk D HW F Cm CA CB CK hA hFont) (hl D HW F Cm CA CB CK hA) (hg D HW F Cm CA CB CK hA)
        (hf D HW F Cm CA CB CK hA) (hγ D HW F Cm CA CB CK hA) (ho D HW F Cm CA CB CK hA))
      (hu D HW F Cm CA CB CK hA)
end Formalism.MainNotions.N.Ln34
