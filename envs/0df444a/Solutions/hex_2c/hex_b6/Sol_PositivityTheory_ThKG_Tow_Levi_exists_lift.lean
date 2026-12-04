-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.Levi.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:07:40.321853+00:00
-- url     : https://prove2.me/submissions/181a765d-8ab1-43e4-8ba1-680a523c4812

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_e6.hex_81.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAlg
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Theorems.hex_ec.hex_21.Thm_PositivityTheory_ThKG_Tow_Levi_mat_ext
import Theorems.hex_12.hex_78.Thm_PositivityTheory_ThKG_Tow_Levi_exists_inf_mat
import Theorems.hex_ab.hex_1d.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_incl
import Theorems.hex_f3.hex_8a.Thm_PositivityTheory_ThKG_Tow_Levi_compFin_cA
import Theorems.hex_25.hex_26.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_cA
import Theorems.hex_8a.hex_ee.Thm_PositivityTheory_ThKG_Tow_Levi_iso_map_piInf
import Theorems.hex_b0.hex_ef.Thm_PositivityTheory_ThKG_Tow_Levi_exists_UA
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Levi
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKG.Tow.Levi
theorem _root_.solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (g g' : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ) (h1 : ∀ w, g w * g' w = 1)
    (h2 : ∀ w, (g w)ᵀ * J.map (τ w).1 * (g w).map star = J.map (τ w).1) :
    ∃ p : UA σ J, (∀ w, (mat p).map (piInf (τ w)) = g w) ∧ ∀ v, (mat p).map (compFin F E v) = 1 := by
  obtain ⟨a, a1, a2⟩ := exists_inf_mat h τ g
  obtain ⟨b, b1, b2⟩ := exists_inf_mat h τ g'
  obtain ⟨p, hp⟩ := exists_UA (σ := σ) (J := J) (g := a) (g' := b)
    (mat_ext h τ (fun w => by rw [Matrix.map_mul, a1, b1, h1, Matrix.map_one _ (map_zero _) (map_one _)])
      fun v => by rw [Matrix.map_mul, a2, b2, mul_one, Matrix.map_one _ (map_zero _) (map_one _)])
    (mat_ext h τ (fun w => by
        rw [iso_map_piInf (fun τ z => piInf_cA h τ z), a1, h2]
        exact Matrix.ext fun i j => (piInf_incl _ _).symm)
      fun v => by
        have e : (a.map (cA σ)).map (compFin F E v) = (a.map (compFin F E v)).map (sigR _ σ) :=
          Matrix.ext fun i j => compFin_cA v _
        rw [Matrix.map_mul, Matrix.map_mul, e, Matrix.transpose_map, a2, Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.transpose_one, one_mul, mul_one])
  exact ⟨p, hp ▸ a1, hp ▸ a2⟩
end PositivityTheory.ThKG.Tow.Levi
