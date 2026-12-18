-- Prove2me | solution 1 for SelectiveDisclosure.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:58:58.736711+00:00
-- url     : https://prove2.me/submissions/f3e48224-bd47-40a1-87b2-e87461f49e76

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

namespace SelectiveDisclosure

namespace T2Aux

/-- A probability mass function on `ℕ` cannot give mass larger than `c` to each of more than
`1 / c` points. -/
theorem card_mul_lt_le_one (p : PMF ℕ) (T : Finset ℕ) (c : ℝ)
    (hT : ∀ t ∈ T, c < (p t).toReal) (hne : T.Nonempty) : (T.card : ℝ) * c < 1 := by
  have hsum : ∑ t ∈ T, (p t).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun t _ => p.apply_ne_top t)]
    have h1 : ∑ t ∈ T, p t ≤ 1 := (ENNReal.sum_le_tsum T).trans_eq p.tsum_coe
    have h2 : (∑ t ∈ T, p t).toReal ≤ (1 : ENNReal).toReal :=
      ENNReal.toReal_mono ENNReal.one_ne_top h1
    simpa using h2
  have hlt : ∑ _t ∈ T, c < ∑ t ∈ T, (p t).toReal := Finset.sum_lt_sum_of_nonempty hne hT
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

end T2Aux

end SelectiveDisclosure

open MeasureTheory SelectiveDisclosure SelectiveDisclosure.T2Aux in
theorem solution {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] [Nonempty A]
    (E : Environment Θ A) (hA1 : E.Assumption1)
    (σstar : ProbabilityMeasure (Belief Θ)) (hA2 : E.IsUniqueOptimal σstar)
    (hθ : ∃ θ : Θ, ∀ π : Belief Θ, Induces σstar π → 0 < (π : Θ → ℝ) θ →
      E.uBar (π : Θ → ℝ) < E.uState θ) :
    ∃ lam > 0, ∃ ηbar > 0, ∀ η, 0 < η → η < ηbar → ∃ n : ℕ, ∀ p : PMF ℕ,
      (∃ T : Finset ℕ, n ≤ T.card ∧ ∀ t ∈ T, lam * η < (p t).toReal) →
      ∀ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A) (ν : ConditionalLaw (Play Θ)),
        IsPEBE E p σs α ν → senderPayoff E p σs α ≤ E.Vbar - η := by
  refine ⟨1, one_pos, 1, one_pos, fun η hη _ => ⟨⌈1 / η⌉₊ + 1, fun p ⟨T, hcard, hT⟩ => ?_⟩⟩
  exfalso
  have hne : T.Nonempty := by
    rw [← Finset.card_pos]; omega
  have key := card_mul_lt_le_one p T (1 * η) hT hne
  have hc : ((⌈1 / η⌉₊ + 1 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast hcard
  have hceil : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (⌈1 / η⌉₊ : ℝ) * η := by
    rw [div_le_iff₀ hη] at hceil; linarith
  push_cast at hc
  nlinarith
