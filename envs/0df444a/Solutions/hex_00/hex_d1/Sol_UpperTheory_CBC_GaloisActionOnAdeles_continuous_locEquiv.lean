-- Prove2me | solution 1 for UpperTheory.CBC.GaloisActionOnAdeles.continuous_locEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T10:41:16.371594+00:00
-- url     : https://prove2.me/submissions/aca01b0f-aa96-42df-b7ff-12abd3d03886

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_cd.hex_74.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSGalAdEx
import Theorems.hex_76.hex_42.Thm_Formalism_L2_SG_Pf_WuDec_locEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af
open UpperTheory UpperTheory.CBC UpperTheory.CBC.GaloisActionOnAdeles
variable {M : Type} [Field M]
namespace UpperTheory.CBC.GaloisActionOnAdeles
theorem _root_.solution (σ : M ≃+* M) (w : InfinitePlace M) : Continuous (locEquiv σ w) :=
  continuous_locMap σ w (placePerm σ w) (placePerm_apply σ w)
end UpperTheory.CBC.GaloisActionOnAdeles
