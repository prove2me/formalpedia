-- Prove2me | solution 1 for UpperTheory.GalC.Alg.qK_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:41:01.462343+00:00
-- url     : https://prove2.me/submissions/6bd9a417-16a7-4e27-9397-597634ef609b

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_e5.hex_25.Thm_UpperTheory_GalC_Alg_cutAct_mk
import Theorems.hex_0a.hex_49.Thm_UpperTheory_GalC_Alg_qK_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
namespace UpperTheory.GalC.Alg
theorem _root_.solution (f : T) (v : FractionRing O ⊗[O] M) :
    (cutAct T act S (resT T S f)).baseChange (FractionRing O) (qK T act S v) =
      qK T act S ((act f).baseChange (FractionRing O) v) := qK_comm T act S (cutAct_mk T act S f) v
end UpperTheory.GalC.Alg
