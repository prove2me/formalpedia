-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.exists_prime_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:07:51.006779+00:00
-- url     : https://prove2.me/submissions/93d0377f-7b10-45a8-9d2d-71407b536ee7

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 E) ∈ P.asIdeal := by
  have h0 : Ideal.absNorm P.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact P.ne_bot
  suffices ∀ n : ℕ, n ≠ 0 → (n : 𝓞 E) ∈ P.asIdeal → ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 E) ∈ P.asIdeal from
    this _ h0 (Ideal.absNorm_mem P.asIdeal)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hmem
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one] at hmem
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hmem)
    have hp := Nat.minFac_prime hn1
    have e : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
    have hm0 : n / n.minFac ≠ 0 := by
      intro h; rw [h, mul_zero] at e; exact hn e
    rw [e] at hmem
    push_cast at hmem
    rcases P.isPrime.mem_or_mem hmem with h | h
    · exact ⟨_, hp, h⟩
    · refine ih _ ?_ hm0 h
      have := hp.two_le
      have : 0 < n / n.minFac := Nat.pos_of_ne_zero hm0
      conv_rhs => rw [e]
      nlinarith
end GlobalTheory.LocalDivisor
