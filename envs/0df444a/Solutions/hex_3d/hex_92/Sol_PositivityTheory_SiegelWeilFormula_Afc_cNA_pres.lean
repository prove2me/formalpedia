-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Afc.cNA_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:57:50.304054+00:00
-- url     : https://prove2.me/submissions/bd4f172b-424b-43a1-9679-bf00e8f3bccf

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_92.hex_19.Thm_GlobalTheory_IsAEOrbitSection_measure_eq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_37.hex_06.Thm_PositivityTheory_SiegelWeilFormula_kfour_nA_top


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
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.Afc
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) {b : GL (Fin n ⊕ Fin n) E} (hb : IsFrame2 σ Y b) {lam : Measure (nA σ Y b)}
    {𝓖 : Set (nA σ Y b)} (hlam : lam.IsAddHaarMeasure) (h𝓖 : IsAddFundamentalDomain (nF σ Y b) 𝓖 lam) (h1 : lam 𝓖 = 1)
    (τ : nA σ Y b ≃ₜ+ nA σ Y b) (hτ : ∀ γ : nA σ Y b, γ ∈ nF σ Y b → τ γ ∈ nF σ Y b)
    (hτ' : ∀ γ : nA σ Y b, γ ∈ nF σ Y b → τ.symm γ ∈ nF σ Y b) :
    MeasurePreserving τ lam lam ∧ IsAddFundamentalDomain (nF σ Y b) (τ '' 𝓖) lam := by
  obtain ⟨hlc, hsc, ht2, hbo⟩ := nA_top hσ hb
  have := hlc; have := hsc; have := hbo
  have hm : Measurable τ := τ.continuous.measurable
  have hm' : Measurable τ.symm := τ.symm.continuous.measurable
  have : (lam.map τ).IsAddHaarMeasure := τ.isAddHaarMeasure_map lam
  have : (lam.map τ.symm).IsAddHaarMeasure := τ.symm.isAddHaarMeasure_map lam
  have e1 := Measure.isAddLeftInvariant_eq_smul (lam.map τ) lam
  have e2 := Measure.isAddLeftInvariant_eq_smul (lam.map τ.symm) lam
  have hq : Measure.QuasiMeasurePreserving τ.symm lam lam := ⟨hm', by
    rw [e2]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  let eF : nF σ Y b ≃ nF σ Y b :=
    { toFun := fun γ => ⟨τ.symm γ.1, hτ' _ γ.2⟩
      invFun := fun γ => ⟨τ γ.1, hτ _ γ.2⟩
      left_inv := fun γ => Subtype.ext (τ.apply_symm_apply γ.1)
      right_inv := fun γ => Subtype.ext (τ.symm_apply_apply γ.1) }
  have hfd : IsAddFundamentalDomain (nF σ Y b) (τ '' 𝓖) lam :=
    h𝓖.image_of_equiv τ.toEquiv hq eF fun γ x => by
      show τ (τ.symm γ.1 + x) = γ.1 + τ x
      rw [map_add, τ.apply_symm_apply]
  refine ⟨⟨hm, ?_⟩, hfd⟩
  have hmeas : lam (τ '' 𝓖) = 1 := (hfd.measure_eq h𝓖).trans h1
  let τm : nA σ Y b ≃ᵐ nA σ Y b := τ.toHomeomorph.toMeasurableEquiv
  have hmap : (lam.map τ) (τ '' 𝓖) = 1 := by
    have : lam.map τ = lam.map τm := rfl
    rw [this, MeasurableEquiv.map_apply]
    have hpre : τm ⁻¹' (τ '' 𝓖) = 𝓖 := Set.preimage_image_eq _ τ.injective
    rw [hpre, h1]
  rw [e1] at hmap ⊢
  rw [Measure.smul_apply, hmeas] at hmap
  have hc : (lam.map τ).addHaarScalarFactor lam = 1 := by
    have h2 : (((lam.map τ).addHaarScalarFactor lam : ℝ≥0) : ENNReal) = 1 := by
      rw [← hmap, ENNReal.smul_def, smul_eq_mul, mul_one]
    exact_mod_cast h2
  rw [hc, one_smul]
end PositivityTheory.SiegelWeilFormula.Afc
