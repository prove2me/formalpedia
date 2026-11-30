-- Prove2me | Definitions.hex_6c.hex_4e.Def_MMSImpossibility_Goods_Base
-- name    : MMSImpossibility_Goods_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:05:43.00842+00:00
-- url     : https://prove2.me/theorems/6c4e2511-2e79-5878-8269-c58a293004cd
-- title:
--   Item-indexing toolkit for the MMS impossibility instance
-- statement:
--   Bookkeeping lemmas for the item set of the Ezra–Garbuz instance (§2.1, PDF p. 7–8).
--
--   The $m = n + 5k$ items are indexed by $\{0,\dots,m-1\}$ and decoded into the goods $Z_j, X_j, Y_j$ $(0\le j<2k)$, $G_h$ $(0\le h<k)$, $P$, $Q$, $D_t$ $(0 \le t < n-2k-2)$ by index ranges. This file provides:
--
--   1. an explicit inverse `encode` of the decoding map, so decoding is injective and every good of the instance is the decoding of a unique index;
--   2. for $n \ge 2k+2$, the decomposition of a sum over all items into sums over the families,
--   $$\sum_{i<m} f(\mathrm{dec}(i)) = \sum_{j<2k} f(Z_j) + \sum_{j<2k} f(X_j) + \sum_{j<2k} f(Y_j) + \sum_{h<k} f(G_h) + f(P) + f(Q) + \sum_{t<n-2k-2} f(D_t);$$
--   3. the count of high goods ($Z_j$, $P$, $Q$, $D_t$): exactly $n$;
--   4. the partition identity $\sum_i \sum_{g\in B_i} f(g) = \sum_g f(g)$ for an allocation, and $v_S(B) = 3w(B) + \rho_S(B)$.
--
--   These are used throughout the proofs of Lemma 6 and Proposition 8.
-- source:
--   Ezra–Garbuz 2026, Improved Impossibility Bounds for Maximin Share Allocations, STOC 2027 submission #115, §2.1 (PDF pp. 7–8), item list and valuations

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance

namespace MMSImpossibility.Goods.Base

open MMSImpossibility.Goods

/-- The decoding map on natural-number indices (same index ranges as `decode`). -/
def decodeN (k : ℕ) (i : ℕ) : Good k :=
  if h1 : i < 2 * k then .Z ⟨i, h1⟩
  else if h2 : i < 4 * k then .X ⟨i - 2 * k, by omega⟩
  else if h3 : i < 6 * k then .Y ⟨i - 4 * k, by omega⟩
  else if h4 : i < 7 * k then .G ⟨i - 6 * k, by omega⟩
  else if i = 7 * k then .P
  else if i = 7 * k + 1 then .Q
  else .D (i - (7 * k + 2))

theorem decode_eq_decodeN (n k : ℕ) (i : Fin (n + 5 * k)) :
    decode n k i = decodeN k i.val := by
  unfold decode decodeN
  split_ifs <;> rfl

/-- The index of a good. -/
def encode {k : ℕ} : Good k → ℕ
  | .Z j => j.val
  | .X j => 2 * k + j.val
  | .Y j => 4 * k + j.val
  | .G h => 6 * k + h.val
  | .P => 7 * k
  | .Q => 7 * k + 1
  | .D t => 7 * k + 2 + t

theorem encode_decodeN (k i : ℕ) : encode (decodeN k i) = i := by
  unfold decodeN
  split_ifs <;> simp only [encode] <;> omega

theorem decodeN_encode {k : ℕ} (g : Good k) : decodeN k (encode g) = g := by
  cases g with
  | Z j => have := j.isLt; unfold decodeN; split_ifs <;> simp_all [encode] <;> omega
  | X j => have := j.isLt; unfold decodeN; split_ifs <;> simp_all [encode] <;> omega
  | Y j => have := j.isLt; unfold decodeN; split_ifs <;> simp_all [encode] <;> omega
  | G j => have := j.isLt; unfold decodeN; split_ifs <;> simp_all [encode] <;> omega
  | P => unfold decodeN; split_ifs <;> simp_all [encode] <;> omega
  | Q => unfold decodeN; split_ifs <;> simp_all [encode] <;> omega
  | D t => unfold decodeN; split_ifs <;> simp_all [encode] <;> omega

theorem encode_decode (n k : ℕ) (i : Fin (n + 5 * k)) : encode (decode n k i) = i.val := by
  rw [decode_eq_decodeN, encode_decodeN]

theorem decode_injective (n k : ℕ) : Function.Injective (decode n k) := by
  intro i j h
  apply Fin.ext
  rw [← encode_decode n k i, ← encode_decode n k j, h]

/-- A good whose index fits in `Fin (n + 5k)` is the decoding of that index. -/
theorem decode_mk (n k : ℕ) (g : Good k) (h : encode g < n + 5 * k) :
    decode n k ⟨encode g, h⟩ = g := by
  rw [decode_eq_decodeN]; exact decodeN_encode g

/-- The goods present in the instance: all but the `D t` with `t ≥ n - 2k - 2`. -/
def Valid (n k : ℕ) : Good k → Prop
  | .D t => 7 * k + 2 + t < n + 5 * k
  | _ => True

theorem encode_lt_of_valid (n k : ℕ) (hn : 2 * k + 2 ≤ n) (g : Good k) (hg : Valid n k g) :
    encode g < n + 5 * k := by
  cases g with
  | Z j => have := j.isLt; simp only [encode]; omega
  | X j => have := j.isLt; simp only [encode]; omega
  | Y j => have := j.isLt; simp only [encode]; omega
  | G h => have := h.isLt; simp only [encode]; omega
  | P => simp only [encode]; omega
  | Q => simp only [encode]; omega
  | D t => simpa [encode, Valid] using hg

/-- The index of a valid good (requires `n ≥ 2k + 2`). -/
def idx (n k : ℕ) (hn : 2 * k + 2 ≤ n) (g : Good k) (hg : Valid n k g) : Fin (n + 5 * k) :=
  ⟨encode g, encode_lt_of_valid n k hn g hg⟩

theorem decode_idx (n k : ℕ) (hn : 2 * k + 2 ≤ n) (g : Good k) (hg : Valid n k g) :
    decode n k (idx n k hn g hg) = g := decode_mk n k g _

theorem valid_decode (n k : ℕ) (i : Fin (n + 5 * k)) : Valid n k (decode n k i) := by
  have h := encode_decode n k i
  have hi := i.isLt
  cases hd : decode n k i with
  | D t => rw [hd] at h; simp only [encode] at h; simp only [Valid]; omega
  | _ => trivial

theorem exists_decode_eq (n k : ℕ) (hn : 2 * k + 2 ≤ n) (g : Good k) (hg : Valid n k g) :
    ∃ i : Fin (n + 5 * k), decode n k i = g := ⟨idx n k hn g hg, decode_idx n k hn g hg⟩

/-- Every non-`D` good is valid. -/
theorem valid_Z (n k : ℕ) (j : Fin (2 * k)) : Valid n k (.Z j) := trivial
theorem valid_X (n k : ℕ) (j : Fin (2 * k)) : Valid n k (.X j) := trivial
theorem valid_Y (n k : ℕ) (j : Fin (2 * k)) : Valid n k (.Y j) := trivial
theorem valid_G (n k : ℕ) (h : Fin k) : Valid n k (.G h) := trivial
theorem valid_P (n k : ℕ) : Valid n k (.P : Good k) := trivial
theorem valid_Q (n k : ℕ) : Valid n k (.Q : Good k) := trivial

/-- Sum over all items, split by families of goods. -/
theorem sum_univ_decode {M : Type*} [AddCommMonoid M] (n k : ℕ) (hn : 2 * k + 2 ≤ n)
    (f : Good k → M) :
    ∑ i : Fin (n + 5 * k), f (decode n k i) =
      (∑ j : Fin (2 * k), f (.Z j)) + (∑ j : Fin (2 * k), f (.X j)) +
      (∑ j : Fin (2 * k), f (.Y j)) + (∑ h : Fin k, f (.G h)) + f .P + f .Q +
      ∑ t ∈ Finset.range (n - 2 * k - 2), f (.D t) := by
  simp_rw [decode_eq_decodeN]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (decodeN k i))]
  have hN : n + 5 * k = 2 * k + (2 * k + (2 * k + (k + (1 + (1 + (n - 2 * k - 2)))))) := by
    omega
  rw [hN]
  simp only [Finset.sum_range_add]
  have e1 : ∑ x ∈ Finset.range (2 * k), f (decodeN k x) = ∑ j : Fin (2 * k), f (.Z j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => f (decodeN k x))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg f (decodeN_encode (Good.Z j))
  have e2 : ∑ x ∈ Finset.range (2 * k), f (decodeN k (2 * k + x)) =
      ∑ j : Fin (2 * k), f (.X j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => f (decodeN k (2 * k + x)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg f (decodeN_encode (Good.X j))
  have e3 : ∑ x ∈ Finset.range (2 * k), f (decodeN k (2 * k + (2 * k + x))) =
      ∑ j : Fin (2 * k), f (.Y j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => f (decodeN k (2 * k + (2 * k + x))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := decodeN_encode (Good.Y j)
    simp only [encode] at h
    rw [show 2 * k + (2 * k + (j : ℕ)) = 4 * k + j by omega, h]
  have e4 : ∑ x ∈ Finset.range k, f (decodeN k (2 * k + (2 * k + (2 * k + x)))) =
      ∑ h : Fin k, f (.G h) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => f (decodeN k (2 * k + (2 * k + (2 * k + x)))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := decodeN_encode (Good.G j)
    simp only [encode] at h
    rw [show 2 * k + (2 * k + (2 * k + (j : ℕ))) = 6 * k + j by omega, h]
  have e5 : ∑ x ∈ Finset.range 1, f (decodeN k (2 * k + (2 * k + (2 * k + (k + x))))) =
      f .P := by
    have h := decodeN_encode (k := k) Good.P
    simp only [encode] at h
    simp only [Finset.sum_range_one]
    rw [show 2 * k + (2 * k + (2 * k + (k + 0))) = 7 * k by omega, h]
  have e6 : ∑ x ∈ Finset.range 1,
      f (decodeN k (2 * k + (2 * k + (2 * k + (k + (1 + x)))))) = f .Q := by
    have h := decodeN_encode (k := k) Good.Q
    simp only [encode] at h
    simp only [Finset.sum_range_one]
    rw [show 2 * k + (2 * k + (2 * k + (k + (1 + 0)))) = 7 * k + 1 by omega, h]
  have e7 : ∑ x ∈ Finset.range (n - 2 * k - 2),
      f (decodeN k (2 * k + (2 * k + (2 * k + (k + (1 + (1 + x))))))) =
      ∑ t ∈ Finset.range (n - 2 * k - 2), f (.D t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := decodeN_encode (k := k) (Good.D t)
    simp only [encode] at h
    rw [show 2 * k + (2 * k + (2 * k + (k + (1 + (1 + t))))) = 7 * k + 2 + t by omega, h]
  rw [e1, e2, e3, e4, e5, e6, e7]
  simp only [add_assoc]

/-- The number of high goods is exactly `n`. -/
theorem card_high (n k : ℕ) (hn : 2 * k + 2 ≤ n) :
    (Finset.univ.filter (fun i : Fin (n + 5 * k) => IsHigh (decode n k i))).card = n := by
  rw [Finset.card_filter]
  rw [sum_univ_decode n k hn (fun g => if IsHigh g then 1 else 0)]
  simp [IsHigh]
  omega

/-- Partition of a sum over all items according to an allocation. -/
theorem sum_bundles {M : Type*} [AddCommMonoid M] {n m : ℕ} (A : Fin m → Fin n)
    (f : Fin m → M) :
    ∑ i : Fin n, ∑ g ∈ bundle A i, f g = ∑ g : Fin m, f g := by
  unfold bundle
  exact Finset.sum_fiberwise Finset.univ A f

theorem mem_bundle {n m : ℕ} (A : Fin m → Fin n) (i : Fin n) (g : Fin m) :
    g ∈ bundle A i ↔ A g = i := by
  simp [bundle]

/-- `v_S(B) = 3 w(B) + ρ_S(B)`. -/
theorem valuation_eq (n : ℕ) (σ : Fin n → (Fin (kOf n) → Fin 2)) (i : Fin n)
    (B : Finset (Fin (n + 5 * kOf n))) :
    valuation n σ i B = 3 * weightB B + corrB (labelSet (σ i)) B := by
  unfold valuation weightB corrB itemValue
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]

theorem contains_iff {n k : ℕ} (B : Finset (Fin (n + 5 * k))) (x : Good k) :
    Contains B x ↔ ∃ g ∈ B, decode n k g = x := Iff.rfl

end MMSImpossibility.Goods.Base


