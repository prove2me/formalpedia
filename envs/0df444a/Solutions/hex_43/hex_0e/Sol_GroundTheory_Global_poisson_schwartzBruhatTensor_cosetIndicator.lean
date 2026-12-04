-- Prove2me | solution 1 for GroundTheory.Global.poisson_schwartzBruhatTensor_cosetIndicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:08:07.379627+00:00
-- url     : https://prove2.me/submissions/46cf7e42-1711-4d9c-a65f-84ec90d75718

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Theorems.hex_7e.hex_fe.Thm_GroundTheory_Global_algebraMap_mem_idealFiniteAdeles_iff
import Theorems.hex_0c.hex_f0.Thm_GroundTheory_Global_exists_sub_mem_idealFiniteAdeles
import Theorems.hex_f8.hex_ec.Thm_GroundTheory_Global_finiteAdelicChar_algebraMap_mul
import Theorems.hex_a2.hex_19.Thm_GroundTheory_Global_summable_norm_iff_and_tsum_eq_of_coset
import Theorems.hex_d8.hex_a8.Thm_GroundTheory_Global_schwartzBruhatTensor_algebraMap
import Theorems.hex_4a.hex_1d.Thm_GroundTheory_Global_algebraMap_sub_mem_idealFiniteAdeles_iff
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0f.hex_fb.Thm_GroundTheory_Global_adelicFourier_schwartzBruhatTensor
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_b4.hex_67.Thm_GroundTheory_Global_cosetIndicator_apply
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_36.hex_fa.Thm_GroundTheory_Global_finiteAdeleMeasure_idealFiniteAdeles_toReal
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_89.hex_63.Thm_GroundTheory_Global_finiteFourier_cosetIndicator
import Theorems.hex_71.hex_5d.Thm_GroundTheory_Global_forall_finiteAdelicChar_mul_eq_one_iff
import Theorems.hex_5e.hex_d8.Thm_GroundTheory_Global_idealLattice_poisson_summation
import Theorems.hex_bd.hex_da.Thm_GroundTheory_Global_idealLattice_summable_norm
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_49.hex_38.Thm_GroundTheory_Global_mixedFourierSchwartz_apply
import Theorems.hex_4b.hex_fb.Thm_GroundTheory_Global_mixedTraceForm_comm
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_71.hex_c5.Thm_GroundTheory_Global_traceDualIdeal_summable_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (φ : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : 𝔸ᶠ[K]) :
    Summable (fun ξ : K ↦ ‖schwartzBruhatTensor φ (cosetIndicator I b) (algebraMap K 𝔸[K] ξ)‖) ∧
      Summable (fun ξ : K ↦
        ‖adelicFourier K (schwartzBruhatTensor φ (cosetIndicator I b)) (algebraMap K 𝔸[K] ξ)‖) ∧
      ∑' ξ : K, schwartzBruhatTensor φ (cosetIndicator I b) (algebraMap K 𝔸[K] ξ) =
        ∑' ξ : K,
          adelicFourier K (schwartzBruhatTensor φ (cosetIndicator I b)) (algebraMap K 𝔸[K] ξ) := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_sub_mem_idealFiniteAdeles I b
  set a := mixedEmbedding K ξ₀
  set μ : ℂ := ((finiteAdeleMeasure K (idealFiniteAdeles I)).toReal : ℂ)

  have hL := summable_norm_iff_and_tsum_eq_of_coset I ξ₀ φ
    (fun ξ ↦ schwartzBruhatTensor φ (cosetIndicator I b) (algebraMap K 𝔸[K] ξ)) fun ξ ↦ by
      rw [schwartzBruhatTensor_algebraMap, cosetIndicator_apply]
      by_cases hξ : ξ - ξ₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K)
      · rw [if_pos ((algebraMap_sub_mem_idealFiniteAdeles_iff hξ₀ ξ).mpr hξ), if_pos hξ, mul_one]
      · rw [if_neg (fun h ↦ hξ ((algebraMap_sub_mem_idealFiniteAdeles_iff hξ₀ ξ).mp h)),
          if_neg hξ, mul_zero]

  have hR := summable_norm_iff_and_tsum_eq_of_coset (traceDualIdeal K I) 0
    (fun x ↦ μ * (mixedFourier K φ x * 𝐞 (mixedTraceForm K x a)))
    (fun η ↦ adelicFourier K (schwartzBruhatTensor φ (cosetIndicator I b)) (algebraMap K 𝔸[K] η))
    fun η ↦ by
      rw [adelicFourier_schwartzBruhatTensor, schwartzBruhatTensor_algebraMap,
        finiteFourier_cosetIndicator, mixedFourierSchwartz_apply, sub_zero]
      by_cases hη : η ∈ (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K)
      · have hη' : algebraMap K 𝔸ᶠ[K] η ∈ idealFiniteAdeles (traceDualIdeal K I) :=
          (algebraMap_mem_idealFiniteAdeles_iff _ η).mpr hη
        rw [if_pos hη, Set.indicator_of_mem (SetLike.mem_coe.mpr hη'), Pi.one_apply, mul_one]
        have hb : b * algebraMap K 𝔸ᶠ[K] η = algebraMap K 𝔸ᶠ[K] ξ₀ * algebraMap K 𝔸ᶠ[K] η +
            (b - algebraMap K 𝔸ᶠ[K] ξ₀) * algebraMap K 𝔸ᶠ[K] η := by ring
        rw [hb, AddChar.map_add_eq_mul,
          (forall_finiteAdelicChar_mul_eq_one_iff I _).mpr hη' _ hξ₀, mul_one,
          finiteAdelicChar_algebraMap_mul, mixedTraceForm_comm K a]
        ring
      · have hη' : algebraMap K 𝔸ᶠ[K] η ∉ idealFiniteAdeles (traceDualIdeal K I) :=
          fun h ↦ hη ((algebraMap_mem_idealFiniteAdeles_iff _ η).mp h)
        rw [if_neg hη, Set.indicator_of_notMem (by simpa using hη'), mul_zero, mul_zero, mul_zero]
  simp only [map_zero, add_zero] at hR
  refine ⟨hL.1.mpr (idealLattice_summable_norm K I φ a), hR.1.mpr ?_, ?_⟩
  · simpa only [norm_mul] using (traceDualIdeal_summable_norm K I φ a).mul_left ‖μ‖
  · rw [hL.2, hR.2, idealLattice_poisson_summation, tsum_mul_left, Complex.real_smul]
    congr 1
    simp only [μ, finiteAdeleMeasure_idealFiniteAdeles_toReal, mul_inv]
    push_cast
    rw [Int.norm_eq_abs]
end GroundTheory.Global
