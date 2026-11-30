-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p1_pow_mem_span_C_pow_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:01.981587+00:00
-- url     : https://prove2.me/submissions/52d6a2cf-5e8a-4cc4-8363-7cf883e35385

import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_mem_of_mem_span_pair
import Theorems.hex_5d.hex_ee.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_pow_mem_span_of_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [hlp : Fact l.Prime] {p1 p2 e u α β : O⟦X⟧}
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
theorem _root_.solution (hp : p1 = C (l : O) * e + u * X ^ l) (m η : ℕ) :
    p1 ^ m ∈ Ideal.span {C (l : O) ^ (m + 1 - (η + l - 1) / l), (X : O⟦X⟧) ^ η} := by
  have hl0 : 0 < l := hlp.out.pos
  have hle : η ≤ l * ((η + l - 1) / l) := by
    have h1 := Nat.div_add_mod (η + l - 1) l
    have h2 := Nat.mod_lt (η + l - 1) hl0
    omega
  have hsub : p1 - u * X ^ l ∈ Ideal.span {(C (l : O) : O⟦X⟧)} := by
    rw [hp, add_sub_cancel_right]
    exact Ideal.mem_span_singleton'.mpr ⟨e, mul_comm _ _⟩
  have h := pow_mem_span_of_sub hsub m ((η + l - 1) / l)
  refine mem_of_mem_span_pair h (Ideal.subset_span (by simp)) ?_
  have e1 : (u * X ^ l) ^ ((η + l - 1) / l) =
      (u ^ ((η + l - 1) / l) * X ^ (l * ((η + l - 1) / l) - η)) * (X : O⟦X⟧) ^ η := by
    rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [e1]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
end Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
