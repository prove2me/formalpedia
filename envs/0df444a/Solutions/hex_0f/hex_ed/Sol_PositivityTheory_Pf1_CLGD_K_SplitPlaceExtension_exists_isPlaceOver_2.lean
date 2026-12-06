-- Prove2me | solution 2 for PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension.exists_isPlaceOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:24.397999+00:00
-- url     : https://prove2.me/submissions/807f0144-1a6c-45d5-9a73-72799520f2fa

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_69.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_SplitPlaceExtension
import Theorems.hex_45.hex_1e.Thm_PositivityTheory_Pf1_CLGD_K_SplitPlaceExtension_val_int_le_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d0.hex_2b.Thm_GlobalTheory_Pst_Induces_valuation_lt_one_iff
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
namespace PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
theorem _root_.solution (A : ValuationSubring Ω) (x₀ : 𝓞 K) (hx₀ : x₀ ≠ 0)
    (hv : A.valuation (algebraMap K Ω (x₀ : K)) < 1) : ∃ v : HeightOneSpectrum (𝓞 K), IsPlaceOver A v := by
  let f : 𝓞 K →+* A := ((algebraMap K Ω).comp (algebraMap (𝓞 K) K)).codRestrict A
    (fun c => (A.valuation_le_one_iff _).1 (val_int_le_one A c))
  have key : ∀ c : 𝓞 K, f c ∈ IsLocalRing.maximalIdeal A ↔ A.valuation (algebraMap K Ω (c : K)) < 1 :=
    fun c => A.valuation_lt_one_iff (f c)
  haveI : (IsLocalRing.maximalIdeal A).IsPrime := Ideal.IsMaximal.isPrime inferInstance
  refine ⟨⟨(IsLocalRing.maximalIdeal A).comap f, Ideal.comap_isPrime _ _, ?_⟩, fun c => ?_⟩
  · intro h0
    have hx : x₀ ∈ (IsLocalRing.maximalIdeal A).comap f := by rw [Ideal.mem_comap, key]; exact hv
    rw [h0, Ideal.mem_bot] at hx
    exact hx₀ hx
  · show _ ↔ c ∈ (IsLocalRing.maximalIdeal A).comap f
    rw [Ideal.mem_comap, key]
end PositivityTheory.Pf1.CLGD.K.SplitPlaceExtension
