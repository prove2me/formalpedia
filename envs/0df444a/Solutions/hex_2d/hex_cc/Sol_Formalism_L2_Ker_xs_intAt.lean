-- Prove2me | solution 1 for Formalism.L2.Ker.xs_intAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:50:53.794358+00:00
-- url     : https://prove2.me/submissions/df814f34-602a-4d2c-af96-8a1e5508bb22

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (a : E) (h : P.valuation E a ≤ 1) :
    ∃ r s : 𝓞 E, s ∉ P.asIdeal ∧ algebraMap (𝓞 E) E s * a = algebraMap (𝓞 E) E r := by
  obtain ⟨r₀, s₀, hs₀, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) a
  have hs0 : s₀ ≠ 0 := nonZeroDivisors.ne_zero hs₀
  have hsE : algebraMap (𝓞 E) E s₀ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hs0
  have hv0 : P.intValuation s₀ ≠ 0 := P.intValuation_ne_zero s₀ hs0
  have hle1 : P.intValuation s₀ ≤ 1 := P.intValuation_le_one s₀
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.intValuation s₀ = WithZero.exp (-(n : ℤ)) := by
    refine ⟨(-(WithZero.log (P.intValuation s₀))).toNat, ?_⟩
    have hl : WithZero.log (P.intValuation s₀) ≤ 0 := by
      rw [WithZero.log_le_iff_le_exp hv0, WithZero.exp_zero]
      exact hle1
    rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log hv0]
  have hsn : s₀ ∈ P.asIdeal ^ n := (P.intValuation_le_pow_iff_mem s₀ n).1 hn.le
  have hsn1 : s₀ ∉ P.asIdeal ^ (n + 1) := fun hm => by
    have h1 := (P.intValuation_le_pow_iff_mem s₀ (n + 1)).2 hm
    rw [hn, WithZero.exp_le_exp] at h1
    push_cast at h1
    omega
  have hrn : r₀ ∈ P.asIdeal ^ n := by
    rw [← intValuation_le_pow_iff_mem, ← hn]
    rw [map_div₀, valuation_of_algebraMap, valuation_of_algebraMap] at h
    exact (div_le_one₀ (zero_lt_iff.2 hv0)).1 h
  obtain ⟨J, hJ⟩ : P.asIdeal ^ n ∣ Ideal.span {s₀} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hsn)
  have hJP : ¬ J ≤ P.asIdeal := fun hle => hsn1 (by
    have h2 : Ideal.span {s₀} ≤ P.asIdeal ^ (n + 1) := by
      rw [hJ, pow_succ]
      exact Ideal.mul_mono_right hle
    exact h2 (Ideal.mem_span_singleton_self _))
  obtain ⟨j, hj, hjP⟩ := SetLike.not_le_iff_exists.1 hJP
  have h3 : r₀ * j ∈ Ideal.span {s₀} := by
    rw [hJ]
    exact Ideal.mul_mem_mul hrn hj
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h3
  refine ⟨t, j, hjP, ?_⟩
  have h4 := congrArg (algebraMap (𝓞 E) E) ht
  rw [map_mul, map_mul] at h4
  rw [mul_div_assoc', div_eq_iff hsE, h4]
  ring
end Formalism.L2.Ker
