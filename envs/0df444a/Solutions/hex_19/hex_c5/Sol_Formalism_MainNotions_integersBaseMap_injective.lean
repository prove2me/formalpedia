-- Prove2me | solution 1 for Formalism.MainNotions.integersBaseMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:21:42.616466+00:00
-- url     : https://prove2.me/submissions/d4f3665f-af69-4e90-ba32-b44c9a9d4125

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_fb.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGuard
import Theorems.hex_67.hex_bd.Thm_Formalism_MainNotions_integersBaseMap_coe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution (D : D7) : Function.Injective (integersBaseMap D) := by
  intro a b h
  have h1 := congrArg (algebraMap (𝓞 D.what₂.LL) D.what₂.LL) h
  rw [integersBaseMap_coe, integersBaseMap_coe] at h1
  exact FaithfulSMul.algebraMap_injective (𝓞 D.LL0) D.LL0 (Subtype.ext h1)
end Formalism.MainNotions
