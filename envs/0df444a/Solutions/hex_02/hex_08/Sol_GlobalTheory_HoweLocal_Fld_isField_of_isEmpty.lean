-- Prove2me | solution 1 for GlobalTheory.HoweLocal.Fld.isField_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:22.408968+00:00
-- url     : https://prove2.me/submissions/98fdd46a-3ec7-46d0-85ea-8e5321dae079

import Mathlib
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFieldTensorOfIsEmptyAlgHom
import Theorems.hex_bb.hex_e9.Thm_GlobalTheory_HoweLocal_Fld_isField_tensor_of_isEmpty_algHom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.HoweLocal
open scoped TensorProduct Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.Fld
open Polynomial
open scoped IntermediateField
namespace GlobalTheory.HoweLocal.Fld
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) → IsField (Fv F v ⊗[F] E) := by
  intro F E _ _ _ _ _ σ hCM v hv
  exact isField_tensor_of_isEmpty_algHom hCM.2.2.1 hv
end GlobalTheory.HoweLocal.Fld
