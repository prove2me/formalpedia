-- Prove2me | Definitions.hex_c9.hex_c3.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_X2
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_X2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:58:56.590761+00:00
-- url     : https://prove2.me/theorems/c9c38817-2ac6-5168-bfad-2d843d03261c
-- title:
--   L28 library X2: the epilogue copy loop
-- statement:
--   The loop of the Lemma 2.8 epilogue that copies a frame of the frame-view memory onto the output tape, iterating the body of library X1, with its invariant, exact memory specification and cost.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_82.hex_c9.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_X1
section SProB1b

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28
def epiInv (K t : ℕ) (c₀ : Config) (k : ℕ) (c : Config) : Prop :=
  c.mem 0 = K ∧ c.mem 6 = t ∧ c.mem 1 = ((10 + k : ℕ) : ℤ) ∧ c.mem 4 = 1 ∧
    c.mem 2 = ((frameAddr K t (10 + k) : ℕ) : ℤ) ∧
    (∀ i < k, c.mem (10 + i) = c₀.mem (frameAddr K t (10 + i))) ∧
    (∀ a, K ≤ a → c.mem a = c₀.mem a)

theorem spec_epiLoop (ω : ℕ → Bool) (K t n Wv : ℕ) (htK : t < K) (hnK : 10 + n < K) :
    Spec ω (Block.forDown 7 4 (Block.straight epiBody))
      (fun c => epiInv K t c 0 c ∧ c.mem 7 = n ∧ c.mem 4 = 1 ∧
        ∀ i < n, wordLen (c.mem (frameAddr K t (10 + i))) ≤ Wv)
      (fun c c' => epiInv K t c n c' ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + n * (2 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wv +
          2 * wordLen (((n + 13) * K : ℕ) : ℤ) + wordLen (((n + 13) * K : ℕ) : ℤ) + 300 +
          forCost 7 4 n) + (adrLen 7 + 3)) := by
  set Wa := wordLen (((n + 13) * K : ℕ) : ℤ)
  let I : Config → ℕ → Config → Prop := fun c₀ k c => epiInv K t c₀ k c ∧
    ∀ i < n, wordLen (c₀.mem (frameAddr K t (10 + i))) ≤ Wv
  have h := spec_forDown (ω := ω) (rn := 7) (r1 := 4) (B := Block.straight epiBody)
    (by decide) n I (2 * Wa + 2 * Wv + 2 * Wa + Wa + 300) ?hI ?hbody
  · refine h.conseq (fun c _ ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h4⟩, h2, h3⟩) ?_
    rintro c c' _ _ _ ⟨⟨hI, _⟩, _, _, hco, hcost⟩
    exact ⟨hI, hco, hcost⟩
  case hI =>
    rintro c₀ k c c' ⟨⟨h0, h6, h1, h4, h2, hcp, hfr⟩, hw⟩ hsame _
    refine ⟨⟨by rw [hsame 0 (by decide)]; exact h0, by rw [hsame 6 (by decide)]; exact h6,
      by rw [hsame 1 (by decide)]; exact h1, by rw [hsame 4 (by decide)]; exact h4,
      by rw [hsame 2 (by decide)]; exact h2, fun i hi => by rw [hsame _ (by omega)]; exact hcp i hi,
      fun a ha => by rw [hsame a (by omega)]; exact hfr a ha⟩, hw⟩
  case hbody =>
    intro c₀ k hk
    refine (spec_straight ω epiBody (by simp [epiBody, Instr.NonJump])).conseq
      (fun _ _ _ => trivial) ?_
    rintro c c' _ _ ⟨⟨⟨h0, h6, h1, h4, h2, hcp, hfr⟩, hw⟩, h7, _⟩ rfl
    have hA : 10 + k < frameAddr K t (10 + k) := by
      have := le_frameAddr K t (10 + k); omega
    obtain ⟨m, co, ct⟩ := epiBody_exec ω c (frameAddr K t (10 + k)) k K h2 h1 h0 h4 hA
    have hval : c.mem (frameAddr K t (10 + k)) = c₀.mem (frameAddr K t (10 + k)) :=
      hfr _ (le_frameAddr K t _)
    have hfa : frameAddr K t (10 + k) + K = frameAddr K t (10 + (k + 1)) := by
      unfold frameAddr; ring
    simp only []
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hw⟩, ?_, ?_, co, ?_⟩
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h0
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h6
    · rw [m, Function.update_self]; rfl
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h4
    · rw [m, Function.update_of_ne (by decide), Function.update_self, hfa]
    · intro i hi
      rw [m, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self, hval]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hcp i (by omega)
    · intro a ha
      rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact hfr a ha
    · rw [m]; simp (disch := omega) only [Function.update_of_ne, h7]
    · rw [m]; simp (disch := omega) only [Function.update_of_ne, h4]
    · have w1 : wordLen ((frameAddr K t (10 + k) + K : ℕ) : ℤ) ≤ Wa := wl_nat_mono (by
        unfold frameAddr
        have h := Nat.mul_le_mul_right K (show k + 13 ≤ n + 13 by omega)
        have e1 : (10 + k + 1) * K + t + K = (k + 12) * K + t := by ring
        have e2 : (k + 13) * K = (k + 12) * K + K := by ring
        rw [e1]; rw [e2] at h
        generalize (k + 12) * K = a at h ⊢; generalize (n + 13) * K = b at h ⊢; omega)
      have w2 : wordLen ((10 + k + 1 : ℕ) : ℤ) ≤ Wa := wl_nat_mono (le_trans (show 10 + k + 1 ≤ n + 13 by omega) (Nat.le_mul_of_pos_right _ (by omega)))
      have w3 : wordLen (K : ℤ) ≤ Wa := wl_nat_mono (Nat.le_mul_of_pos_left K (by omega))
      have w4 : wordLen (c.mem (frameAddr K t (10 + k))) ≤ Wv := by rw [hval]; exact hw k hk
      show (execs epiBody ω c).cost ≤ c.cost + (2 * Wa + 2 * Wv + 2 * Wa + Wa + 300)
      rw [hfa] at ct
      have w1' : wordLen ((frameAddr K t (10 + (k + 1)) : ℕ) : ℤ) ≤ Wa := by rw [← hfa]; exact w1
      clear_value Wa
      generalize wordLen ((frameAddr K t (10 + (k + 1)) : ℕ) : ℤ) = x1 at *
      generalize wordLen (c.mem (frameAddr K t (10 + k))) = x2 at *
      generalize wordLen ((10 + k + 1 : ℕ) : ℤ) = x3 at *
      generalize wordLen (K : ℤ) = x4 at *
      clear * - ct w1' w2 w3 w4
      generalize (execs epiBody ω c).cost = y at *
      linarith

end L28
end SubsetSumPartialMatch.SubsetSum

end SProB1b


