-- Prove2me | solution 1 for UpperTheory.V.Loc.PstExact.charPol_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:42:22.312494+00:00
-- url     : https://prove2.me/submissions/dca5c508-d1e6-42f8-afd2-8dbf8cdbeead

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_a6.hex_27.Thm_UpperTheory_V_Loc_PstExact_charpoly_exact
import Theorems.hex_9f.hex_71.Thm_UpperTheory_V_Loc_PstExact_letter_exact
import Theorems.hex_69.hex_97.Thm_UpperTheory_V_Loc_PstExact_dmap_exact
import Theorems.hex_a6.hex_02.Thm_UpperTheory_V_Loc_PstExact_isPst_exact
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_70.hex_b6.Thm_GlobalTheory_Pst_DpstMap_charPol_wdPst
import Theorems.hex_ca.hex_f3.Thm_GlobalTheory_Pst_DpstMap_wdLin_mk
import Theorems.hex_8e.hex_07.Thm_GlobalTheory_Pst_DpstMap_wdLin_wdRho
import Theorems.hex_15.hex_4b.Thm_GlobalTheory_Pst_LetterDim_finrank_wdSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Pst.DpstMap.wdLin_mk



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (ι : Om l ≃+* ℂ)
  {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) {LL : FinExt l}
include T
namespace UpperTheory.V.Loc.PstExact
theorem _root_.solution
    {V₀ V₁ V₂ : Type} [AddCommGroup V₀] [Module ↥LL.1 V₀] [Module ℚ_[l] V₀] [IsScalarTower ℚ_[l] ↥LL.1 V₀]
    [AddCommGroup V₁] [Module ↥LL.1 V₁] [Module ℚ_[l] V₁] [IsScalarTower ℚ_[l] ↥LL.1 V₁]
    [AddCommGroup V₂] [Module ↥LL.1 V₂] [Module ℚ_[l] V₂] [IsScalarTower ℚ_[l] ↥LL.1 V₂]
    [FiniteDimensional ↥LL.1 V₀] [FiniteDimensional ↥LL.1 V₁] [FiniteDimensional ↥LL.1 V₂]
    {ρ₀ : Representation ↥LL.1 ↥(GK Bw.Kw) V₀} {ρ₁ : Representation ↥LL.1 ↥(GK Bw.Kw) V₁}
    {ρ₂ : Representation ↥LL.1 ↥(GK Bw.Kw) V₂}
    {i : V₀ →ₗ[↥LL.1] V₁} {p : V₁ →ₗ[↥LL.1] V₂} (hi : ∀ g v, i (ρ₀ g v) = ρ₁ g (i v))
    (hp : ∀ g v, p (ρ₁ g v) = ρ₂ g (p v)) (h1 : Function.Injective i) (h2 : Function.Exact i p)
    (h3 : Function.Surjective p) (hV : IsPst P ρ₁) :
    IsPst P ρ₀ ∧ IsPst P ρ₂ ∧ ∀ σ, (wdPst P ι Bw h hj ρ₁).charPol σ =
      (wdPst P ι Bw h hj ρ₀).charPol σ * (wdPst P ι Bw h hj ρ₂).charPol σ := by
  obtain ⟨p₀, p₂, hs⟩ := isPst_exact P hi hp T h1 h2 h3 hV
  obtain ⟨-, e2⟩ := dmap_exact P hi hp h1 h2
  refine ⟨p₀, p₂, fun σ => ?_⟩
  haveI := p₀.finite
  haveI := hV.finite
  haveI := p₂.finite
  rw [charPol_wdPst P ι Bw h hj ρ₀ p₀, charPol_wdPst P ι Bw h hj ρ₁ hV, charPol_wdPst P ι Bw h hj ρ₂ p₂]
  refine charpoly_exact (wdLin P ι hi) (wdLin P ι hp) ?_ ?_ ?_ (fun x => ?_) _ _ _
    (wdLin_wdRho P ι Bw h hj hi σ) (wdLin_wdRho P ι Bw h hj hp σ)
  · letI := algC ι LL
    exact letter_exact _ _ _ ℂ (urC ι) _ _ _ _ e2 hs
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← span_wdMk P ι ρ₂, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := hs x
    exact ⟨wdMk P ι ρ₁ x, rfl⟩
  · rw [LetterDim.finrank_wdSpace l P ι _ _ _ ρ₀ p₀, LetterDim.finrank_wdSpace l P ι _ _ _ ρ₁ hV,
      LetterDim.finrank_wdSpace l P ι _ _ _ ρ₂ p₂]
    have h5 := p.finrank_range_add_finrank_ker
    rw [h2.linearMap_ker_eq, LinearMap.finrank_range_of_inj h1, LinearMap.range_eq_top.2 h3, finrank_top] at h5
    omega
  · have : (wdLin P ι hp).comp (wdLin P ι hi) = 0 := LinearMap.ext_on_range (span_wdMk P ι ρ₀) fun x => by
      rw [LinearMap.comp_apply, wdLin_mk, wdLin_mk, e2.apply_apply_eq_zero, wdMk_zero, LinearMap.zero_apply]
    exact LinearMap.congr_fun this x
end UpperTheory.V.Loc.PstExact
