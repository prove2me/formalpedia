-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.par_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:20:09.910536+00:00
-- url     : https://prove2.me/submissions/d10d44c9-c00c-4db0-b69b-318a5bee59c3

import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_fe.hex_83.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_IsFrPlane
import Theorems.hex_b6.hex_e3.Thm_PositivityTheory_ThKEnd_Grp_exists_decomp_of_fa_incV_x_eq_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Tow.Levi
variable {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁}
namespace PositivityTheory.ThKEnd.Grp
theorem _root_.solution (hyx : form σ W.J H.y H.x ≠ 0) (hH : IsPlane σ H W W₁) {t : (AE F E)ˣ} {m : UA σ W.J}
    (h1 : mat m *ᵥ incV F H.x = t.1 • incV F H.x)
    (h2 : ∀ z, ∃ a : AE F E, mat m *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x) : Par H.x t m :=
  ⟨h1, fun w hw => by
    obtain ⟨z, a, rfl⟩ := exists_decomp_of_fa_incV_x_eq_zero hyx hH hw
    obtain ⟨b, hb⟩ := h2 z
    refine ⟨b + a * t - a, ?_⟩
    rw [Matrix.mulVec_add, hb, Matrix.mulVec_smul, h1, smul_smul, sub_smul, add_smul]
    abel⟩
end PositivityTheory.ThKEnd.Grp
