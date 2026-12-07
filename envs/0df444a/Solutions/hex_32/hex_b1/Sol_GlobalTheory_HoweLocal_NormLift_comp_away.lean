-- Prove2me | solution 1 for GlobalTheory.HoweLocal.NormLift.comp_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:33.328035+00:00
-- url     : https://prove2.me/submissions/58534f8c-dd7e-4000-a28b-aebbc637126f

import Mathlib
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureUAt
import Definitions.hex_d5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftECompFinOfAt
import Definitions.hex_a7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLiftEEqZero
import Theorems.hex_b9.hex_37.Thm_GlobalTheory_HoweLocal_NormLift_map_liftE_eq_zero
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_6f.hex_b1.Thm_GlobalTheory_HoweLocal_norm_map_tensor
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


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
noncomputable section
open GlobalTheory GlobalTheory.HoweLocal GlobalTheory.HoweLocal.NormLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HoweLocal.NormLift
theorem _root_.solution {B : Type} [CommRing B] [Algebra F B] (f : AF F →ₐ[F] B) (v : Pl F)
    (hf : ∀ b, f (GlobalTheory.LatVac.liftV v b) = 0) (y : Fv F v ⊗[F] E) (a : Fv F v) :
    f (Algebra.norm (AF F) (1 + GlobalTheory.HoweLocal.liftE v y : AF F ⊗[F] E)) = f (1 + GlobalTheory.LatVac.liftV v a) := by
  rw [← GlobalTheory.HoweLocal.norm_map_tensor, map_add (Algebra.TensorProduct.map f (AlgHom.id F E)),
    map_liftE_eq_zero f v hf, add_zero, map_one, map_one, map_add f, hf, add_zero, map_one]
end GlobalTheory.HoweLocal.NormLift
