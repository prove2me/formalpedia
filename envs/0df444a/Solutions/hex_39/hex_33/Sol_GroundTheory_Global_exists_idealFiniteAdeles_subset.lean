-- Prove2me | solution 1 for GroundTheory.Global.exists_idealFiniteAdeles_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:11:18.09758+00:00
-- url     : https://prove2.me/submissions/7a49bf24-4934-44e8-8ab5-93764ade120b

import Mathlib
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Theorems.hex_53.hex_e3.Thm_GroundTheory_Global_exists_forall_mul_mem_of_mem_nhds
import Theorems.hex_a3.hex_8d.Thm_GroundTheory_Global_exists_mem_ideal_intValuation_eq
import Theorems.hex_bb.hex_54.Thm_GroundTheory_Global_inv_mul_le_one_iff_withZero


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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Measure WithZero
  Topology Filter
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {W : Set 𝔸ᶠ[K]} (hW : W ∈ 𝓝 (0 : 𝔸ᶠ[K])) :
    ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, (idealFiniteAdeles I : Set 𝔸ᶠ[K]) ⊆ W := by
  obtain ⟨d, hd0, hd⟩ := exists_forall_mul_mem_of_mem_nhds hW
  have h𝔞 : Ideal.span {d} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : ((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rwa [Ne, FractionalIdeal.coeIdeal_eq_zero]
  refine ⟨Units.mk0 _ hI, fun x hx ↦ ?_⟩
  have hdK : (algebraMap (𝓞 K) K d) ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)]
  set y : 𝔸ᶠ[K] := algebraMap K 𝔸ᶠ[K] (algebraMap (𝓞 K) K d)⁻¹ * x with hy
  have hxy : x = algebraMap K 𝔸ᶠ[K] (algebraMap (𝓞 K) K d) * y := by
    rw [hy, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hdK, map_one, one_mul]
  rw [hxy]
  refine hd y fun v ↦ ?_
  change (((algebraMap (𝓞 K) K d)⁻¹ : K) : v.adicCompletion K) * x v ∈ v.adicCompletionIntegers K
  obtain ⟨z, hz, hzv⟩ := exists_mem_ideal_intValuation_eq v h𝔞
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hle : exp (-FractionalIdeal.count K v
      ((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) ≤ v.intValuation d := by
    rw [← hzv, map_mul]
    exact mul_le_of_le_one_left' (v.intValuation_le_one r)
  have hxv := hx v
  rw [mem_adicCompletionIntegers, Valuation.map_mul, valuedAdicCompletion_eq_valuation', map_inv₀,
    valuation_of_algebraMap]
  refine (inv_mul_le_one_iff_withZero ?_).mpr (hxv.trans hle)
  rw [Ne, ← valuation_of_algebraMap (K := K), map_eq_zero]
  exact hdK
end GroundTheory.Global
