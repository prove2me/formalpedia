-- Prove2me | solution 1 for Formalism.L2.Ker.ab_read_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:42:07.831255+00:00
-- url     : https://prove2.me/submissions/525680ff-f402-4a84-af09-2a5babf46c32

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Theorems.hex_cc.hex_3e.Thm_Formalism_L2_Ker_ab_one_of_mem
import Theorems.hex_bf.hex_03.Thm_Formalism_L2_Ker_ab_int_exp
import Theorems.hex_ac.hex_5c.Thm_Formalism_L2_Ker_ab_crt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.Ker
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (h : P ≠ Q) {r : 𝓞 E} (hr : r ≠ 0) :
    ∃ b : 𝓞 E, b ≠ 0 ∧ OneAt P (algebraMap (𝓞 E) E b / algebraMap (𝓞 E) E r) ∧ OneAt Q (algebraMap (𝓞 E) E b) := by
  obtain ⟨k, hk⟩ := ab_int_exp P hr
  obtain ⟨b, h1, h2⟩ := ab_crt h (k + 1) r
  have hrE : algebraMap (𝓞 E) E r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).2 hr
  have hv : P.valuation E (algebraMap (𝓞 E) E b - algebraMap (𝓞 E) E r) < P.valuation E (algebraMap (𝓞 E) E r) := by
    have e1 : P.valuation E (algebraMap (𝓞 E) E b - algebraMap (𝓞 E) E r) = P.intValuation (b - r) := by
      rw [← map_sub]; exact P.valuation_of_algebraMap _
    have e2 : P.valuation E (algebraMap (𝓞 E) E r) = P.intValuation r := P.valuation_of_algebraMap _
    rw [e1, e2, hk]
    refine lt_of_le_of_lt ((P.intValuation_le_pow_iff_mem _ _).2 h1) ?_
    rw [WithZero.exp_lt_exp]
    push_cast
    omega
  refine ⟨b, ?_, ?_, ab_one_of_mem h2⟩
  · rintro rfl
    rw [map_zero, zero_sub, Valuation.map_neg] at hv
    exact lt_irrefl _ hv
  · unfold OneAt
    have e : algebraMap (𝓞 E) E b / algebraMap (𝓞 E) E r - 1 = (algebraMap (𝓞 E) E b - algebraMap (𝓞 E) E r) / algebraMap (𝓞 E) E r := by field_simp
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hrE))).2 hv
end Formalism.L2.Ker
