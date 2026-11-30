-- Prove2me | solution 1 for PI.FinOrdRedOne.Bridge.maximalIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:01:37.905834+00:00
-- url     : https://prove2.me/submissions/faed4d87-74e3-4a98-9a2e-d469650a3296

import Definitions.hex_18.hex_ad.Def_Formalism_PeriodIntegrals_FinOrdRedOne
import Definitions.hex_6e.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderReduction_EqOneOfIsOfFinOrder
import Definitions.hex_14.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderReduction_Bridge
import Theorems.hex_91.hex_9a.Thm_PI_FinOrdRedOne_Bridge_valued_natCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FinOrdRedOne PI.FinOrdRedOne.Bridge
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Ideal WithZero
variable {E : Type} [Field E] [NumberField E]
namespace PI.FinOrdRedOne.Bridge
theorem _root_.solution (p : ℕ) (hp : p.Prime) (hU : Unram E p)
    (P : HeightOneSpectrum (𝓞 E)) (hpP : (p : 𝓞 E) ∈ P.asIdeal) :
    IsLocalRing.maximalIdeal (OP E P) = span {((p : ℕ) : OP E P)} := by
  have hint := HeightOneSpectrum.adicCompletionIntegers.integers (K := E) (v := P)
  have hvp := valued_natCast p hp hU P hpP
  have hp0 : ((p : ℕ) : P.adicCompletion E) ≠ 0 := by
    intro h; rw [h, map_zero] at hvp; exact exp_ne_zero hvp.symm
  apply le_antisymm
  · intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hint.isUnit_iff_valuation_eq_one] at hx
    have hle : Valued.v (x : P.adicCompletion E) ≤ 1 := x.2
    have hlt : Valued.v (x : P.adicCompletion E) < 1 := lt_of_le_of_ne hle hx
    have hle1 : Valued.v (x : P.adicCompletion E) ≤ exp (-1 : ℤ) := by
      by_cases h0 : Valued.v (x : P.adicCompletion E) = 0
      · rw [h0]; exact zero_le
      rw [← exp_log h0] at hlt ⊢
      rw [← exp_zero, exp_lt_exp] at hlt
      rw [exp_le_exp]
      omega
    have hy : (x : P.adicCompletion E) / (p : P.adicCompletion E) ∈
        P.adicCompletionIntegers E := by
      rw [mem_adicCompletionIntegers, map_div₀, hvp, div_le_one₀ (zero_lt_iff.mpr exp_ne_zero)]
      exact hle1
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨_, hy⟩, ?_⟩
    apply Subtype.ext
    push_cast
    exact div_mul_cancel₀ _ hp0
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, hint.isUnit_iff_valuation_eq_one]
    change Valued.v (((p : ℕ) : OP E P) : P.adicCompletion E) ≠ 1
    push_cast
    rw [hvp, ← exp_zero, Ne, exp_inj]
    omega
end PI.FinOrdRedOne.Bridge
