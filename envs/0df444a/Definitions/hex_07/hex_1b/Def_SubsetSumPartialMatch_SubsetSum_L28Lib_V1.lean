-- Prove2me | Definitions.hex_07.hex_1b.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_V1
-- name    : SubsetSumPartialMatch_SubsetSum_L28Lib_V1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:38:45.807745+00:00
-- url     : https://prove2.me/theorems/071b7d75-6252-5aa1-8e9f-3c0daf90042b
-- title:
--   L28 library V1: subexponential envelopes and a uniform partial-match constant
-- statement:
--   Closure properties of functions that are $o(n)$ in the exponent (sums, products, constants, polynomials in $n+B(n)$ for a subexponential envelope $B$), the fact that $\log_2$ of such a polynomial factor is $o(n)$, a uniform constant for an admissible partial-match program obtained by bounding its finitely many small instances, and elementary bounds on word lengths.
--
--   **Formalization Note** Infrastructure for the formal proof of Lemma 2.8 (recovering a solution from surviving records); sorry-free.
-- source:
--   Subset Sum via Partial Match, Lemma 2.8 (proof, p. 14) and Section 2 algorithm description (pp. 11-12)

import Mathlib
import Definitions.hex_3e.hex_a7.Def_SubsetSumPartialMatch_SubsetSum_L28Lib_U1
section SFinB

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace L28

def SubE (f : ℕ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, f n ≤ (2 : ℝ) ^ (δ * n)

theorem SubE.mul {f g : ℕ → ℝ} (hf : SubE f) (hg : SubE g) (hf0 : ∀ n, 0 ≤ f n)
    (hg0 : ∀ n, 0 ≤ g n) : SubE (fun n => f n * g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : (2 : ℝ) ^ (δ * n) = 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e]
  exact mul_le_mul (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn)) (hg0 n)
    (by positivity)

theorem SubE.add {f g : ℕ → ℝ} (hf : SubE f) (hg : SubE g) : SubE (fun n => f n + g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by positivity)
  obtain ⟨N3, h3⟩ : ∃ N3 : ℕ, 2 / δ ≤ N3 := exists_nat_ge _
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn3 : (2 / δ : ℝ) ≤ n := h3.trans (by exact_mod_cast le_of_max_le_right hn)
  have hδn : 1 ≤ δ / 2 * n := by
    rw [div_le_iff₀ hδ] at hn3; nlinarith
  have e : (2 : ℝ) ^ (δ * n) = 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have h2le : (2 : ℝ) ≤ 2 ^ (δ / 2 * n) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ 2 ^ (δ / 2 * n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδn
  have := h1 n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have := h2 n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  rw [e]; nlinarith

theorem SubE.const (K : ℝ) : SubE (fun _ => K) := by
  intro δ hδ
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  refine ⟨N, fun n hn => ?_⟩
  have : ((2 : ℝ) ^ δ) ^ n = 2 ^ (δ * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [← this]; exact hN n hn

theorem SubE.linear : SubE (fun n => (n : ℝ)) := by
  intro δ hδ
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hpos : (0 : ℝ) < (2 ^ δ) ^ n := by positivity
  rw [pow_one, div_lt_one hpos] at h
  have : ((2 : ℝ) ^ δ) ^ n = 2 ^ (δ * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  linarith

theorem SubE.env {B : ℕ → ℕ} (hB : IsSubexpEnvelope B) : SubE (fun n => (B n : ℝ)) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hB.2.eventually (Iio_mem_nhds hδ))
  refine ⟨N + 1, fun n hn => ?_⟩
  have h := hN n (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB1 : (1 : ℝ) ≤ B n := by exact_mod_cast hB.1 n
  have h' : Real.logb 2 (B n) / n < δ := h
  rw [div_lt_iff₀ hnpos] at h'
  have : (B n : ℝ) = 2 ^ (Real.logb 2 (B n)) := by
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  show (B n : ℝ) ≤ _
  rw [this]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h'.le

theorem logb_littleO {f : ℕ → ℝ} (hf : SubE f) (h1 : ∀ n, 1 ≤ f n) :
    Asymptotics.IsLittleO Filter.atTop (fun n => Real.logb 2 (f n)) (fun n : ℕ => (n : ℝ)) := by
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  obtain ⟨N, hN⟩ := hf c hc
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hf0 : 0 < f n := lt_of_lt_of_le one_pos (h1 n)
  have hl0 : 0 ≤ Real.logb 2 (f n) := Real.logb_nonneg (by norm_num) (h1 n)
  have hl : Real.logb 2 (f n) ≤ c * n := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hf0]; exact hN n hn
  rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg (Nat.cast_nonneg n)]; exact hl

theorem fin_bound (m : ℕ) (P : Program) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (A : List (BinStr m)) (B : List (QueryStr m)), A.Nodup → B.Nodup →
      (∃ out, Outputs P blankTape (pmWords A B) out) → CostWithin P blankTape (pmWords A B) T := by
  let S : Set (List (BinStr m) × List (QueryStr m)) :=
    {l | l.length ≤ Fintype.card (BinStr m)} ×ˢ {l | l.length ≤ Fintype.card (QueryStr m)}
  have hS : S.Finite := (List.finite_length_le _ _).prod (List.finite_length_le _ _)
  have hex : ∀ p : List (BinStr m) × List (QueryStr m), ∃ T : ℝ,
      (∃ out, Outputs P blankTape (pmWords p.1 p.2) out) →
        CostWithin P blankTape (pmWords p.1 p.2) T := by
    intro p
    by_cases h : ∃ out, Outputs P blankTape (pmWords p.1 p.2) out
    · obtain ⟨out, t, hh, -⟩ := h
      exact ⟨_, fun _ => ⟨t, hh, le_rfl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using hex
  obtain ⟨M, hM⟩ := (hS.image T).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun A B hA hB ho => (hT (A, B) ho).mono ?_⟩
  exact le_trans (hM ⟨(A, B), ⟨hA.length_le_card, hB.length_le_card⟩, rfl⟩) (le_max_left _ _)

theorem pm_uniform {P : Program} {C : ℝ} {N : ℕ} (hC : 0 ≤ C) {le re : ℝ}
    (h : ∀ (m : ℕ), Even m → ∀ (A : List (BinStr m)) (B : List (QueryStr m)),
      A.Nodup → B.Nodup → (∀ y ∈ B, 2 * (specified y).card = m) →
      Outputs P blankTape (pmWords A B) (decisionWords (∃ x ∈ A, ∃ y ∈ B, Matches x y)) ∧
      (N ≤ m → CostWithin P blankTape (pmWords A B)
        (C * (1 + (2 : ℝ) ^ (le * m) * A.length + (2 : ℝ) ^ (re * m) * B.length)))) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ (m : ℕ) (A : List (BinStr m)) (B : List (QueryStr m)), Even m →
      A.Nodup → B.Nodup → (∀ y ∈ B, 2 * (specified y).card = m) →
      Outputs P blankTape (pmWords A B) (decisionWords (∃ x ∈ A, ∃ y ∈ B, Matches x y)) ∧
      CostWithin P blankTape (pmWords A B)
        (Cq * (1 + (2 : ℝ) ^ (le * m) * A.length + (2 : ℝ) ^ (re * m) * B.length)) := by
  choose T hT0 hT using fun m => fin_bound m P
  have hS0 : 0 ≤ ∑ m ∈ Finset.range N, T m := Finset.sum_nonneg fun m _ => hT0 m
  refine ⟨C + ∑ m ∈ Finset.range N, T m, add_nonneg hC hS0, fun m A B hm hA hB hsp => ?_⟩
  obtain ⟨ho, hc⟩ := h m hm A B hA hB hsp
  refine ⟨ho, ?_⟩
  have hX : 1 ≤ 1 + (2 : ℝ) ^ (le * m) * A.length + (2 : ℝ) ^ (re * m) * B.length := by
    have : 0 ≤ (2 : ℝ) ^ (le * m) * A.length := by positivity
    have : 0 ≤ (2 : ℝ) ^ (re * m) * B.length := by positivity
    linarith
  rcases le_or_gt N m with hNm | hNm
  · exact (hc hNm).mono (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  · refine (hT m A B hA hB ⟨_, ho⟩).mono ?_
    have h1 : T m ≤ ∑ m ∈ Finset.range N, T m :=
      Finset.single_le_sum (fun i _ => hT0 i) (Finset.mem_range.2 hNm)
    have h2 : C + ∑ m ∈ Finset.range N, T m ≤
        (C + ∑ m ∈ Finset.range N, T m) * (1 + (2 : ℝ) ^ (le * m) * A.length +
          (2 : ℝ) ^ (re * m) * B.length) := le_mul_of_one_le_right (by linarith) hX
    linarith

theorem wordsLen_cons (x : ℤ) (xs : List ℤ) : wordsLen (x :: xs) = wordLen x + wordsLen xs := by
  simp [wordsLen]

theorem wordLen_le_wordsLen : ∀ (ws : List ℤ) (x : ℤ), x ∈ ws → wordLen x ≤ wordsLen ws
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    rw [wordsLen_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := wordLen_le_wordsLen ys x h; omega

theorem natAbs_lt_wordLen (x : ℤ) : x.natAbs < 2 ^ wordLen x := by
  unfold wordLen
  exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem wordLen_le_pow {v : ℤ} {m : ℕ} (h : v.natAbs ≤ 2 ^ m) : wordLen v ≤ m + 2 := by
  unfold wordLen
  have : Nat.size v.natAbs ≤ m + 1 := Nat.size_le.2 (lt_of_le_of_lt h
    (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

theorem inst_abs {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) (Bn : ℕ) (hb : instanceBits z τ ≤ Bn) :
    (∀ i, (z i).natAbs ≤ 2 ^ Bn) ∧ τ.natAbs ≤ 2 ^ Bn := by
  have key : ∀ x ∈ instanceWords z τ, x.natAbs ≤ 2 ^ Bn := fun x hx =>
    (natAbs_lt_wordLen x).le.trans (Nat.pow_le_pow_right (by norm_num)
      ((wordLen_le_wordsLen _ x hx).trans hb))
  exact ⟨fun i => key _ (by simp [instanceWords]), key _ (by simp [instanceWords])⟩

theorem binEntropy_le_one' (t : ℝ) : binEntropy t ≤ 1 := by
  have h := Real.binEntropy_le_log_two (p := t)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : binEntropy t = Real.binEntropy t / Real.log 2 := by
    unfold binEntropy hgen xlog2 Real.binEntropy
    rw [Real.log_inv, Real.log_inv]
    simp only [Real.logb, Real.log_one]
    field_simp
    ring
  rw [e, div_le_one hl]; exact h

theorem splitPoint_le {n w : ℕ} {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2)
    (hw : w ≤ n / 6) (hn : 0 < n) : splitPoint n l r (density n w) ≤ n := by
  unfold splitPoint
  set s := density n w with hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 ≤ s := by rw [hs]; unfold density; positivity
  have hs1 : s ≤ 1 := by
    rw [hs]; unfold density; rw [div_le_one hnR]
    have : (w : ℝ) * 6 ≤ n := by exact_mod_cast (by omega : w * 6 ≤ n)
    linarith
  have hE : 1 + binEntropy s + s - 2 * (l - r) * (1 - s) ≤ 4 := by
    have := binEntropy_le_one' s
    have : 0 ≤ l * (1 - s) := mul_nonneg hl (by linarith)
    have : r * (1 - s) ≤ 1 / 2 := by nlinarith
    nlinarith
  set x := (n : ℝ) / 6 * (1 + binEntropy s + s - 2 * (l - r) * (1 - s)) / 2 with hx
  have hxn : x ≤ n / 3 := by
    rw [hx]
    have : (n : ℝ) / 6 * (1 + binEntropy s + s - 2 * (l - r) * (1 - s)) ≤ n / 6 * 4 :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    linarith
  have hfl : (⌊x⌋₊ : ℝ) ≤ n / 3 := by
    by_cases h0 : 0 ≤ x
    · exact (Nat.floor_le h0).trans hxn
    · rw [Nat.floor_of_nonpos (by linarith)]; push_cast; positivity
  have : ((2 * ⌊x⌋₊ : ℕ) : ℝ) ≤ n := by push_cast; linarith
  exact_mod_cast this

end L28
end SubsetSumPartialMatch.SubsetSum

end SFinB


