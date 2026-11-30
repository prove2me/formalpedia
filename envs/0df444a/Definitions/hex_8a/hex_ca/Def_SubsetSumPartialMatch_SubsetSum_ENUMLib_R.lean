-- Prove2me | Definitions.hex_8a.hex_ca.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_R
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_R
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:22:05.467744+00:00
-- url     : https://prove2.me/theorems/8acadc9b-6e29-50de-b357-81df284ca050
-- title:
--   ENUM library R: virtual buckets and collected pairs
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. The collection pass is organised as one loop over $2N_2$ virtual buckets; this library proves that the emitted records are exactly the surviving pairs (in a fixed order).
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_f6.hex_48.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_G
import Definitions.hex_b2.hex_5d.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_H
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def recF (n : ℕ) (E : ℕ → ℕ → ℕ → ℤ) (ps : List (ℕ × ℕ)) (i : ℕ) : ℤ :=
  if i / n < ps.length then E (ps.getD (i / n) (0, 0)).1 (ps.getD (i / n) (0, 0)).2 (i % n) else 0

theorem recF_nil (n : ℕ) (E : ℕ → ℕ → ℕ → ℤ) (i : ℕ) : recF n E [] i = 0 := by
  simp [recF]

theorem recF_emit (n t1 l1 c1 d1 t2 l2 c2 d2 tc1 bc1 tc2 bc2 k1 k2 : ℕ) (E : ℕ → ℕ → ℕ → ℤ)
    (ps : List (ℕ × ℕ)) (hn : 0 < n) (h1 : t1 + l1 ≤ n) (h2 : c1 + d1 ≤ n) (h3 : t2 + l2 ≤ n)
    (h4 : c2 + d2 ≤ n)
    (hdj : ∀ j, (t1 ≤ j ∧ j < t1 + l1 ∨ c1 ≤ j ∧ j < c1 + d1) →
      ¬ (t2 ≤ j ∧ j < t2 + l2 ∨ c2 ≤ j ∧ j < c2 + d2))
    (hE : ∀ j, E k1 k2 j = hv t1 l1 c1 d1 tc1 bc1 j + hv t2 l2 c2 d2 tc2 bc2 j) (i : ℕ) :
    wput (ps.length * n) t2 l2 c2 d2 tc2 bc2
      (wput (ps.length * n) t1 l1 c1 d1 tc1 bc1 (recF n E ps)) i = recF n E (ps ++ [(k1, k2)]) i := by
  have hi : i = i / n * n + i % n := (Nat.div_add_mod' i n).symm
  have hr : i % n < n := Nat.mod_lt _ hn
  generalize hq : i / n = q at hi
  generalize hrr : i % n = r at hi hr
  set L := ps.length with hL
  rcases lt_trichotomy q L with hlt | heq | hgt
  · have hqn : (q + 1) * n ≤ L * n := Nat.mul_le_mul_right _ hlt
    have : i < L * n := by rw [add_mul, one_mul] at hqn; omega
    unfold wput recF
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hq, hrr,
      if_pos hlt, List.length_append, if_pos (by simp; omega), List.getD_append _ _ _ _ hlt]
  · subst heq
    have hgd : (ps ++ [(k1, k2)]).getD L (0, 0) = (k1, k2) := by
      rw [hL, List.getD_append_right _ _ _ _ le_rfl]; simp
    have hrec : ∀ i', i' / n = L → recF n E ps i' = 0 := fun i' h => by
      unfold recF; rw [h, if_neg (by omega)]
    have rhs : recF n E (ps ++ [(k1, k2)]) i = E k1 k2 r := by
      unfold recF; rw [hq, hrr, if_pos (by simp [hL]), hgd]
    rw [rhs, hE r]
    unfold wput hv
    rw [hrec i hq]
    have e1 : ∀ a, (L * n + a ≤ i ↔ a ≤ r) := fun a => by omega
    have e2 : ∀ a b, (i < L * n + a + b ↔ r < a + b) := fun a b => by omega
    simp only [e1, e2]
    have s1 : i - (L * n + t1) = r - t1 := by omega
    have s2 : i - (L * n + c1) = r - c1 := by omega
    have s3 : i - (L * n + t2) = r - t2 := by omega
    have s4 : i - (L * n + c2) = r - c2 := by omega
    rw [s1, s2, s3, s4]
    by_cases B1 : t1 ≤ r ∧ r < t1 + l1
    · have nT2 : ¬ (t2 ≤ r ∧ r < t2 + l2) := fun h => hdj r (Or.inl B1) (Or.inl h)
      have nC2 : ¬ (c2 ≤ r ∧ r < c2 + d2) := fun h => hdj r (Or.inl B1) (Or.inr h)
      simp only [if_neg nT2, if_neg nC2, if_pos B1, add_zero]
    · by_cases B2 : c1 ≤ r ∧ r < c1 + d1
      · have nT2 : ¬ (t2 ≤ r ∧ r < t2 + l2) := fun h => hdj r (Or.inr B2) (Or.inl h)
        have nC2 : ¬ (c2 ≤ r ∧ r < c2 + d2) := fun h => hdj r (Or.inr B2) (Or.inr h)
        simp only [if_neg nT2, if_neg nC2, if_neg B1, if_pos B2, add_zero]
      · simp only [if_neg B1, if_neg B2, zero_add]
  · have hqn : (L + 1) * n ≤ q * n := Nat.mul_le_mul_right _ hgt
    have : (L + 1) * n ≤ i := by omega
    rw [add_mul, one_mul] at this
    unfold wput recF
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hq,
      if_neg (by omega), List.length_append, if_neg (by simp; omega)]

section Col
variable (N1 : ℕ) (Bf : ℕ → ℕ) (bk cntv : ℕ → ℕ) (surv : ℕ → ℕ → Bool)

def part (u j : ℕ) : List (ℕ × ℕ) :=
  (((blist Bf N1 (bk u)).take j).filter (fun k1 => surv k1 (u / 2))).map fun k1 => (k1, u / 2)

def Em (c j : ℕ) : List (ℕ × ℕ) :=
  (List.range (c - 1)).flatMap (fun u => part N1 Bf bk surv u (cntv u)) ++
    part N1 Bf bk surv (c - 1) j

theorem part_succ (u j : ℕ) (hj : j < (blist Bf N1 (bk u)).length) :
    part N1 Bf bk surv u (j + 1) = part N1 Bf bk surv u j ++
      (if surv ((blist Bf N1 (bk u)).getD j 0) (u / 2) then
        [((blist Bf N1 (bk u)).getD j 0, u / 2)] else []) := by
  unfold part
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.filter_append, List.map_append]
  simp only [Option.toList_some, List.getD_eq_getElem _ _ hj]
  congr 1
  split_ifs with h <;> simp [h]

theorem Em_succ (c j : ℕ) (hj : j < (blist Bf N1 (bk (c - 1))).length) :
    Em N1 Bf bk cntv surv c (j + 1) = Em N1 Bf bk cntv surv c j ++
      (if surv ((blist Bf N1 (bk (c - 1))).getD j 0) ((c - 1) / 2) then
        [((blist Bf N1 (bk (c - 1))).getD j 0, (c - 1) / 2)] else []) := by
  unfold Em; rw [part_succ N1 Bf bk surv _ _ hj, List.append_assoc]

theorem Em_hdr (c : ℕ) (hc : 0 < c) :
    Em N1 Bf bk cntv surv (c + 1) 0 = Em N1 Bf bk cntv surv c (cntv (c - 1)) := by
  unfold Em
  have : c + 1 - 1 = (c - 1) + 1 := by omega
  rw [this, List.range_succ, List.flatMap_append, List.flatMap_singleton]
  simp [part]

theorem Em_zero_hdr : Em N1 Bf bk cntv surv 1 0 = Em N1 Bf bk cntv surv 0 0 := by
  simp [Em, part]

theorem Em_last (c : ℕ) (hc : 0 < c) :
    Em N1 Bf bk cntv surv c (cntv (c - 1)) =
      (List.range c).flatMap (fun u => part N1 Bf bk surv u (cntv u)) := by
  unfold Em
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  simp

theorem flatMap_two {α : Type} (F : ℕ → List α) (N : ℕ) :
    (List.range (2 * N)).flatMap F = (List.range N).flatMap (fun k => F (2 * k) ++ F (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.flatMap_append, List.flatMap_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_singleton, List.flatMap_singleton, List.append_assoc]

end Col

theorem col_pairs (N1 N2 : ℕ) (Bf Af Bbf : ℕ → ℕ) (tw : ℕ) (htw : tw ≤ 1)
    (surv : ℕ → ℕ → Bool) :
    (List.range (2 * N2)).flatMap (fun u => part N1 Bf
        (fun u => if u % 2 = 0 then Af (u / 2) else Bbf (u / 2)) surv u
        ((blist Bf N1 (if u % 2 = 0 then Af (u / 2) else Bbf (u / 2))).length *
          (if u % 2 = 0 then 1 else tw))) =
      pairs N1 N2 Bf Af Bbf (decide (tw = 1)) surv := by
  rw [flatMap_two]
  unfold pairs
  congr 1; funext k
  have e0 : 2 * k % 2 = 0 := by omega
  have e1 : (2 * k + 1) % 2 = 1 := by omega
  have d0 : 2 * k / 2 = k := by omega
  have d1 : (2 * k + 1) / 2 = k := by omega
  simp only [part, e0, e1, d0, d1, if_true, mul_one, List.take_length, cand, List.filter_append,
    List.map_append, show (1 : ℕ) = 0 ↔ False by decide, if_false]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htw with h | h <;> subst h <;> simp [blist]

end VM
end SubsetSumPartialMatch.SubsetSum


