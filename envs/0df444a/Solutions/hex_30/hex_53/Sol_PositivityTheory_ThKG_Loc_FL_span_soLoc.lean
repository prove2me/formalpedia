-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.FL.span_soLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:52.025067+00:00
-- url     : https://prove2.me/submissions/f3e86114-8363-4d66-8d16-0c891c9e0ef8

import Definitions.hex_1e.hex_05.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_KAtCompact
import Definitions.hex_96.hex_0c.Def_Development_WeilBound_ThetaLifts_LocalTheory_AdmissiblePureTensorSchwartz
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_71.hex_df.Def_Development_WeilBound_ThetaLifts_SmallCones_SoDefs
import Definitions.hex_e1.hex_11.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_FullOfSoLoc
import Definitions.hex_99.hex_d0.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_SpanSoLoc
import Theorems.hex_9e.hex_e3.Thm_Formalism_IndefR_Bridge_ClassPres_det_ne
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_4c.hex_39.Thm_PositivityTheory_KCo_full_of_soLoc
import Theorems.hex_8b.hex_21.Thm_PositivityTheory_ThKCT_Fr_IsFr_span
import Theorems.hex_76.hex_73.Thm_PositivityTheory_ThKCT_Fr_det_ne
import Theorems.hex_80.hex_6c.Thm_PositivityTheory_ThKG_Loc_Side_std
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.FL
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin PositivityTheory.ThKCT
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
  {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
namespace PositivityTheory.ThKG.Loc.FL
theorem _root_.solution (hL : LinEx) {B : Base F E} (hB : B.IsGood σ) {r s r' s'} (hX : X.IsHerm σ B r s) (hW : W.IsSkew σ B r' s')
    (M : Model σ X W) {v : Pl F} (t : E →ₐ[F] Fv F v) {φ} (h : φ ∈ Submodule.span ℂ (M.SoLoc B.ψ t)) : φ ∈ M.SoLoc B.ψ t := by
  obtain ⟨⟨ι, hι⟩, -⟩ := hL F E σ B n d X W M r s r' s' hB hX hW v t
  refine ⟨(Submodule.span_le.2 fun _ h => h.1 : _ ≤ SB _) h, ι, hι, fun Y hY => ?_⟩
  have : Submodule.span ℂ (M.SoLoc B.ψ t) ≤ LinearMap.ker (LinearMap.proj Y ∘ₗ ι) := Submodule.span_le.2 fun χ hχ =>
    PositivityTheory.KCo.full_of_soLoc M hB.cm hB.std (Fr.det_ne (.inl hX)) (Fr.det_ne (.inr hW)) hι hχ Y hY
  exact this h
end PositivityTheory.ThKG.Loc.FL
