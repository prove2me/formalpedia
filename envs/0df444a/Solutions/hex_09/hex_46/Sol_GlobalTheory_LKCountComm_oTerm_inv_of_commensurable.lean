-- Prove2me | solution 1 for GlobalTheory.LKCountComm.oTerm_inv_of_commensurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:57:03.118645+00:00
-- url     : https://prove2.me/submissions/f57ad5d1-c44d-4399-86fb-fdfd1b42a606

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOpenCompact
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_d1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPointCountOneClassCommensurable
import Theorems.hex_3a.hex_63.Thm_GlobalTheory_LKCountComm_vol_conj_of_commensurable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_45.hex_64.Thm_GlobalTheory_BCT_OrbProd_map_conj_mul_three_subgroup_of_mem
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_5e.hex_d6.Thm_GlobalTheory_LKCount_OrbKProd_f_inv
import Theorems.hex_54.hex_1e.Thm_GlobalTheory_LKCount_OrbKProd_inf_map_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCountComm
variable {G : Type} [Group G]
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount.OrbKProd
namespace GlobalTheory.LKCountComm
theorem _root_.solution (θ : G →* G) (K : Subgroup G) (δ : G) (f : G → ℂ)
    (hK : ∀ x : G, (K.map (MulAut.conj x).toMonoidHom).Commensurable K)
    (hf : ∀ k ∈ K, ∀ y, f (k⁻¹ * y * θ k) = f y)
    (hvol : ∀ t ∈ twCent θ δ, vol (twCent θ δ ⊓ K) ((twCent θ δ ⊓ K).map (MulAut.conj t).toMonoidHom) = 1)
    {t k : G} (ht : t ∈ twCent θ δ) (hk : k ∈ K) (x : G) :
    oTerm θ K (twCent θ δ ⊓ K) δ f (t * x * k) = oTerm θ K (twCent θ δ ⊓ K) δ f x := by
  unfold oTerm
  rw [f_inv θ K δ f hf ht hk x, map_conj_mul_three_subgroup_of_mem K hk, GlobalTheory.LKCount.OrbKProd.inf_map_conj _ _ ht,
    vol_conj_of_commensurable _ K hK ht (hvol t ht) x]
end GlobalTheory.LKCountComm
