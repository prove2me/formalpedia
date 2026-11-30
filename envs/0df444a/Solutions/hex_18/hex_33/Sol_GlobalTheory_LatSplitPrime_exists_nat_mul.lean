-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.exists_nat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:11.96473+00:00
-- url     : https://prove2.me/submissions/54d9e537-5139-4b61-aac4-ac2cc2186ab3

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution {q : ℕ} (hq : q.Prime) {k : ℕ} (c : Fin k → 𝓞 E) (h0 : ∀ i, c i ≠ 0)
    (hc : ∀ i, IsCoprime (c i) (q : 𝓞 E)) : ∃ (N : ℕ) (m : Fin k → 𝓞 E), ¬ q ∣ N ∧ ∀ i, m i * c i = N := by
  have h1 : ∀ i, ∃ N : ℕ, ¬ q ∣ N ∧ c i ∣ (N : 𝓞 E) := fun i => by
    have h2 : Ideal.absNorm (Ideal.span {c i}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact h0 i
    have h3 := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {c i}))
    obtain ⟨j, N, hN, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd h2 q hq.ne_one
    rw [e, Nat.cast_mul, Nat.cast_pow] at h3
    exact ⟨N, hN, (hc i).pow_right.dvd_of_dvd_mul_left h3⟩
  choose N hN hd using h1
  have h4 : ∀ i, ∃ m, m * c i = ((∏ j, N j : ℕ) : 𝓞 E) := fun i => by
    obtain ⟨m, hm⟩ := (hd i).trans (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))
    exact ⟨m, by rw [hm, mul_comm]⟩
  choose m hm using h4
  refine ⟨_, m, fun hh => ?_, hm⟩
  obtain ⟨i, -, hi⟩ := (hq.prime.dvd_finset_prod_iff _).1 hh
  exact hN i hi
end GlobalTheory.LatSplitPrime
