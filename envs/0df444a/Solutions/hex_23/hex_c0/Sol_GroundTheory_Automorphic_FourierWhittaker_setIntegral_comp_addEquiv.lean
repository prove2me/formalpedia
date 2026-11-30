-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.setIntegral_comp_addEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:08:30.360245+00:00
-- url     : https://prove2.me/submissions/ef6b6599-2abb-45e4-8936-65adf158cb8e

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Theorems.hex_dd.hex_b1.Thm_GroundTheory_Automorphic_FourierWhittaker_isAddFundamentalDomain_vecDomain
import Theorems.hex_1b.hex_aa.Thm_GroundTheory_Automorphic_FourierWhittaker_vecMeasure_vecDomain
import Theorems.hex_8e.hex_64.Thm_GroundTheory_Automorphic_FourierWhittaker_isCompact_closure_vecDomain
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution (T : (ι → 𝔸[K]) ≃+ (ι → 𝔸[K])) (hT : Continuous T)
    (hT' : Continuous T.symm)
    (hTD : IsAddFundamentalDomain (vecLattice K ι) (T '' vecDomain K ι) (vecMeasure K ι))
    {f : (ι → 𝔸[K]) → ℂ} (hf : ∀ ξ ∈ vecLattice K ι, ∀ x, f (ξ + x) = f x) :
    ∫ x in vecDomain K ι, f (T x) ∂vecMeasure K ι = ∫ x in vecDomain K ι, f x ∂vecMeasure K ι := by
  set μ := vecMeasure K ι
  set D := vecDomain K ι
  let Te : (ι → 𝔸[K]) ≃ₜ (ι → 𝔸[K]) :=
    { toEquiv := T.toEquiv, continuous_toFun := hT, continuous_invFun := hT' }
  have hme : MeasurableEmbedding Te := Te.measurableEmbedding
  set ν := μ.map Te
  have : ν.IsAddHaarMeasure := T.isAddHaarMeasure_map μ hT hT'
  have himage : T '' D = Te '' D := rfl
  have hcl : IsCompact (closure (T '' D)) :=
    (isCompact_closure_vecDomain.image hT).closure_of_subset (image_mono subset_closure)
  have hνTD : ν (T '' D) = 1 := by
    rw [himage, hme.map_apply, Te.preimage_image, vecMeasure_vecDomain]
  have hμTD : μ (T '' D) = 1 := by
    rw [hTD.measure_eq isAddFundamentalDomain_vecDomain, vecMeasure_vecDomain]
  have hscal : ∀ s ⊆ T '' D, ν s = ν.addHaarScalarFactor μ • μ s := fun s hs =>
    Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure ν μ
      (hcl.closure_of_subset (hs.trans subset_closure))
  have hc1 : (ν.addHaarScalarFactor μ : ENNReal) = 1 := by
    have := hscal _ subset_rfl
    rw [hνTD, hμTD, ENNReal.smul_def, smul_eq_mul, mul_one] at this
    exact this.symm
  have hc : ∀ s ⊆ T '' D, ν s = μ s := fun s hs => by
    rw [hscal s hs, ENNReal.smul_def, smul_eq_mul, hc1, one_mul]
  have hres : ν.restrict (T '' D) = μ.restrict (T '' D) := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact hc _ inter_subset_right
  calc ∫ x in D, f (T x) ∂μ = ∫ x in Te ⁻¹' (Te '' D), f (Te x) ∂μ := by
        rw [Te.preimage_image]; rfl
    _ = ∫ y in Te '' D, f y ∂ν := (hme.setIntegral_map f _).symm
    _ = ∫ y in T '' D, f y ∂μ := by rw [← himage, hres]
    _ = ∫ x in D, f x ∂μ :=
        hTD.setIntegral_eq isAddFundamentalDomain_vecDomain fun g x => hf g g.2 x
end GroundTheory.Automorphic.FourierWhittaker
