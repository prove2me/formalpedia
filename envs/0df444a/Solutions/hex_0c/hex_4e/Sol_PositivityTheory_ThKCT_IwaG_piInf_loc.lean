-- Prove2me | solution 1 for PositivityTheory.ThKCT.IwaG.piInf_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:22:39.813609+00:00
-- url     : https://prove2.me/submissions/f9ea08e9-5d11-4750-941e-7c41918c0408

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_5e.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_IwaGlob
import Theorems.hex_89.hex_67.Thm_PositivityTheory_ThKCT_IwaG_compInf_smul
import Theorems.hex_a9.hex_44.Thm_P2M_PositivityTheory_ThKCT_IwaG_map_one__25f011610a21
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ea.hex_37.Thm_GlobalTheory_ThK_Dbl_Euler_at_iff
import Theorems.hex_c1.hex_ad.Thm_PositivityTheory_ThKCT_Fr_IsFr_ext
import Theorems.hex_24.hex_5d.Thm_PositivityTheory_ThKG_Tow_Levi_ad_ext
import Theorems.hex_6a.hex_b8.Thm_PositivityTheory_ThKG_Tow_Levi_exists_inf
import Theorems.hex_2c.hex_b6.Thm_PositivityTheory_ThKG_Tow_Levi_exists_lift
import Theorems.hex_a8.hex_d6.Thm_PositivityTheory_ThKG_Tow_Levi_exists_move
import Theorems.hex_c7.hex_35.Thm_PositivityTheory_ThKG_Tow_Levi_hf_apply
import Theorems.hex_d5.hex_9e.Thm_PositivityTheory_ThKG_Tow_Levi_hf_mulVec
import Theorems.hex_8a.hex_ee.Thm_PositivityTheory_ThKG_Tow_Levi_iso_map_piInf
import Theorems.hex_81.hex_7e.Thm_PositivityTheory_ThKG_Tow_Levi_iso_of_hf
import Theorems.hex_25.hex_26.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_cA
import Theorems.hex_ab.hex_1d.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_incl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open PositivityTheory.ThKG.Tow.Levi (hf hf_apply hf_mulVec iso_of_hf exists_move piInf_incl piInf_cA iso_map_piInf exists_lift exists_inf ad_ext)
open PositivityTheory.ThK (latW KAt)
open PositivityTheory.ThKCT.IwaG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n r s : ℕ} {X : Spc F E n} {x : Fin n → E} {v : Pl F}
namespace PositivityTheory.ThKCT.IwaG
theorem _root_.solution {p : UA σ X.J} (hp : p ∈ UAt σ X (evFin F v)) {w : InfinitePlace F} (τ : EmbOver E w) :
    (mat p).map (piInf τ) = 1 := by
  rw [← map_one' (piInf τ)]
  ext i j
  have e : idem v • (mat p - 1) i j = (mat p - 1) i j := congrFun (congrFun (at_iff.1 hp) i) j
  rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub, ← Matrix.sub_apply, ← e, piInf,
    RingHom.comp_apply, compInf_smul, show evInf F w (idem v) = 0 from rfl, zero_smul, map_zero]
end PositivityTheory.ThKCT.IwaG
