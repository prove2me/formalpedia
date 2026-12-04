-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Place.exists_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:15.644584+00:00
-- url     : https://prove2.me/submissions/7148e5f9-3a18-4e19-a33b-347231210d63

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactOfUnits
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Theorems.hex_60.hex_f9.Thm_PositivityTheory_SiegelWeilFormula_Place_compFin_finOne
import Theorems.hex_5e.hex_c8.Thm_PositivityTheory_SiegelWeilFormula_Place_ad_ext
import Theorems.hex_41.hex_f7.Thm_PositivityTheory_SiegelWeilFormula_Place_piInf_finOne
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_64.hex_1d.Thm_GlobalTheory_ThK_Dbl_St_compFin_smul
import Theorems.hex_97.hex_74.Thm_GlobalTheory_ThK_Dbl_St_piInf_smul
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd
import Theorems.hex_24.hex_5d.Thm_PositivityTheory_ThKG_Tow_Levi_ad_ext
import Theorems.hex_6a.hex_b8.Thm_PositivityTheory_ThKG_Tow_Levi_exists_inf
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Place
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.Place
theorem _root_.solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) :
    ∃ s : (InfinitePlace F → ℂ) → AE F E, Continuous s ∧ (∀ x w, piInf (τ w) (s x) = x w) ∧
      (∀ x, finOne F • s x = 0) ∧ (∀ x y, s (x + y) = s x + s y) ∧ (∀ x y, s (x * y) = s x * s y) := by
  have := h.1
  have hr : ∀ w : InfinitePlace F, w.IsReal := fun w => IsTotallyReal.isReal w
  let ρ : (InfinitePlace F → ℝ) → AF F := fun t =>
    pairA F (fun w => (InfinitePlace.Completion.isometryEquivRealOfIsReal (hr w)).symm (t w)) 0
  have hρ : Continuous ρ := by
    have : Continuous fun (t : InfinitePlace F → ℝ) (w : InfinitePlace F) =>
        (InfinitePlace.Completion.isometryEquivRealOfIsReal (hr w)).symm (t w) :=
      continuous_pi fun w => (IsometryEquiv.continuous _).comp (continuous_apply w)
    exact this.prodMk continuous_const
  have eρ : ∀ t w, InfinitePlace.Completion.extensionEmbedding w ((ρ t).1 w) = t w := fun t w => by
    rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply (hr w)]
    exact congrArg _ ((InfinitePlace.Completion.isometryEquivRealOfIsReal (hr w)).apply_symm_apply (t w))
  obtain ⟨a, ha, -⟩ := PositivityTheory.ThKG.Tow.Levi.exists_inf h τ fun _ => Complex.I
  let s : (InfinitePlace F → ℂ) → AE F E := fun z => ρ (fun w => (z w).re) • 1 + ρ (fun w => (z w).im) • a
  have hs1 : ∀ x w, piInf (τ w) (s x) = x w := fun x w => by
    change piInf (τ w) (ρ (fun w => (x w).re) • 1 + ρ (fun w => (x w).im) • a) = x w
    rw [map_add, St.piInf_smul, St.piInf_smul, eρ, eρ, ha, map_one, mul_one, Complex.re_add_im]
  have hs2 : ∀ x v, compFin F E v (s x) = 0 := fun x v => by
    change compFin F E v (ρ (fun w => (x w).re) • 1 + ρ (fun w => (x w).im) • a) = 0
    rw [map_add, St.compFin_smul v rfl, St.compFin_smul v rfl, add_zero]
  have hc : Continuous s := by
    have h1 : Continuous fun z : InfinitePlace F → ℂ => ρ fun w => (z w).re :=
      hρ.comp (continuous_pi fun w => Complex.continuous_re.comp (continuous_apply w))
    have h2 : Continuous fun z : InfinitePlace F → ℂ => ρ fun w => (z w).im :=
      hρ.comp (continuous_pi fun w => Complex.continuous_im.comp (continuous_apply w))
    have h3 : ∀ b : AE F E, Continuous fun x : AF F => x • b := fun b =>
      Continuous.fun_smul (f := fun x : AF F => x) (g := fun _ => b) continuous_id' continuous_const
    exact Continuous.fun_add (f := fun z : InfinitePlace F → ℂ => ρ (fun w => (z w).re) • (1 : AE F E))
      (g := fun z => ρ (fun w => (z w).im) • a) ((h3 1).comp' h1) ((h3 a).comp' h2)
  clear_value s
  have ext' : ∀ b c : AE F E, (∀ w, piInf (τ w) b = piInf (τ w) c) → (∀ v, compFin F E v b = compFin F E v c) → b = c :=
    fun b c h1 h2 => PositivityTheory.ThKG.Tow.Levi.ad_ext h τ h1 h2
  refine ⟨s, hc, hs1, fun x => ?_, fun x y => ?_, fun x y => ?_⟩
  · refine ext' _ _ (fun w => ?_) fun v => ?_
    · rw [piInf_finOne, map_zero]
    · rw [compFin_finOne, hs2, map_zero]
  · refine ext' _ _ (fun w => ?_) fun v => ?_
    · rw [map_add, hs1, hs1, hs1, Pi.add_apply]
    · rw [map_add, hs2, hs2, hs2, add_zero]
  · refine ext' _ _ (fun w => ?_) fun v => ?_
    · rw [map_mul, hs1, hs1, hs1, Pi.mul_apply]
    · rw [map_mul, hs2, hs2, hs2, zero_mul]
end PositivityTheory.SiegelWeilFormula.Place
