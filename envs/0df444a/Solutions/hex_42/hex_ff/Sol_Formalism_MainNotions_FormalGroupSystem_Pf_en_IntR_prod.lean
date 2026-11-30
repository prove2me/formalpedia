-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.en_IntR_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:51:55.318588+00:00
-- url     : https://prove2.me/submissions/57a5f47c-8514-4edb-9c82-28aca36e1f4c

import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_85.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm
import Theorems.hex_aa.hex_0c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_mul
import Theorems.hex_ac.hex_80.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_IntR_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {ι K : Type} [Field K] {R : Subring K}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {α : Type} (s : Finset α) (f : α → MvPowerSeries ι K) (h : ∀ a ∈ s, IntR R (f a)) :
    IntR R (∏ a ∈ s, f a) :=
  Finset.prod_induction f (IntR R) (fun _ _ => en_IntR_mul) en_IntR_one h
end Formalism.MainNotions.FormalGroupSystem.Pf
