-- Prove2me | solution 1 for GroundTheory.Global.exists_sub_mem_idealFiniteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:00.619582+00:00
-- url     : https://prove2.me/submissions/5e55185f-5e4f-4097-8b09-e8d9be7017be

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Theorems.hex_17.hex_ba.Thm_GroundTheory_Global_mem_fractionalIdeal_iff_forall_valuation_le
import Theorems.hex_da.hex_35.Thm_GroundTheory_Global_exists_sub_mem_integralFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : 𝔸ᶠ[K]) :
    ∃ ξ : K, b - algebraMap K 𝔸ᶠ[K] ξ ∈ idealFiniteAdeles I := by
  obtain ⟨d, hdI, hd0⟩ : ∃ d ∈ (I : FractionalIdeal (𝓞 K)⁰ K), d ≠ 0 := by
    have hne : ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) ≠ ⊥ := by
      rw [Ne, FractionalIdeal.coeToSubmodule_eq_bot]
      exact I.ne_zero
    exact Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨k, hk⟩ := exists_sub_mem_integralFiniteAdeles (R := 𝓞 K) (algebraMap K 𝔸ᶠ[K] d⁻¹ * b)
  refine ⟨d * k, fun v ↦ ?_⟩
  have hb : b - algebraMap K 𝔸ᶠ[K] (d * k) = algebraMap K 𝔸ᶠ[K] d *
      (algebraMap K 𝔸ᶠ[K] d⁻¹ * b - algebraMap K 𝔸ᶠ[K] k) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hd0, map_one, one_mul, map_mul]
  have hdv := (mem_fractionalIdeal_iff_forall_valuation_le I d).mp hdI v
  have hkv : Valued.v ((algebraMap K 𝔸ᶠ[K] d⁻¹ * b - algebraMap K 𝔸ᶠ[K] k) v) ≤ 1 := hk v
  rw [hb]
  change Valued.v ((d : v.adicCompletion K) * _) ≤ _
  rw [Valuation.map_mul, valuedAdicCompletion_eq_valuation']
  calc v.valuation K d * Valued.v ((algebraMap K 𝔸ᶠ[K] d⁻¹ * b - algebraMap K 𝔸ᶠ[K] k) v)
      ≤ exp (-FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)) * 1 := mul_le_mul' hdv hkv
    _ = _ := mul_one _
end GroundTheory.Global
