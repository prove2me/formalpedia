-- Prove2me | Definitions.hex_78.hex_b1.Def_RNotes_PartI_Chapter11_Entry_11_3_5_Proof
-- name    : RNotes_PartI_Chapter11_Entry_11_3_5_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:24:39.649639+00:00
-- url     : https://prove2.me/theorems/78b1e991-482d-5d50-9f86-9071a87efc23
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_3_5_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_3_5_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 70 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_3_5_Proof of the rnote repository at 10f18208.

import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Definitions.hex_12.hex_85.Def_RNotes_PartII_Chapter01_Entry_1_5_3
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Definitions.hex_6e.hex_03.Def_RNotesQseries_Chapter07_RRStep1
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Finite Gaussian certificate for Slater (25), a limiting Bailey
summation with remaining parameter q and base q^2, and the confluent Heine
specialization needed for Entry 11.3.5. -/

namespace RNotes.PartI.Chapter11.Entry_11_3_5_Proof

open RNotes RNotes.PartII.Chapter01 Filter
open scoped BigOperators Topology

noncomputable section

set_option maxHeartbeats 2000000

private def gaussianZ (q : ℂ) (N : ℕ) (k : ℤ) : ℂ :=
  RNotesQseries.PartII.Ch07.gBz q N k

/-! The following zero-extended Pascal and symmetry proofs are copied
from the pinned Entry_3_5_5, in this separate namespace. -/

private lemma gaussianZ_zero_right (q : ℂ) (N : ℕ) :
    gaussianZ q N 0 = 1 := by
  simp [gaussianZ, RNotesQseries.PartII.Ch07.gBz]

/-- Lower q-Pascal with the Gaussian coefficient zero-extended to every
integer lower index. -/
private theorem gaussianZ_lower (q : ℂ) (N : ℕ) (k : ℤ) :
    gaussianZ q (N + 1) k = gaussianZ q N k +
      q ^ ((N : ℤ) + 1 - k).toNat * gaussianZ q N (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · unfold gaussianZ
    rw [RNotesQseries.PartII.Ch07.gBz_neg q (N + 1) k hk,
      RNotesQseries.PartII.Ch07.gBz_neg q N k hk,
      RNotesQseries.PartII.Ch07.gBz_neg q N (k - 1) (by omega)]
    ring
  · subst hk
    rw [gaussianZ_zero_right, gaussianZ_zero_right]
    unfold gaussianZ
    rw [RNotesQseries.PartII.Ch07.gBz_neg q N ((0 : ℤ) - 1)
      (by norm_num)]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) :=
      ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hm : 1 ≤ m := by exact_mod_cast hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    unfold gaussianZ
    rw [show ((l + 1 : ℕ) : ℤ) - 1 = ((l : ℕ) : ℤ) by push_cast; ring,
      RNotesQseries.PartII.Ch07.gBz_natCast,
      RNotesQseries.PartII.Ch07.gBz_natCast,
      RNotesQseries.PartII.Ch07.gBz_natCast]
    by_cases hln : l + 1 ≤ N
    · have hrec :
          RNotesQseries.gaussianBinom q (N + 1) (l + 1) =
            RNotesQseries.gaussianBinom q N (l + 1) +
              q ^ (N - l) * RNotesQseries.gaussianBinom q N l := rfl
      rw [hrec,
        show ((N : ℤ) + 1 - ((l + 1 : ℕ) : ℤ)).toNat = N - l by
          push_cast; omega]
    · by_cases hnl : N = l
      · rw [← hnl,
          RNotesQseries.PartI.Ch03.gaussianBinom_self,
          RNotesQseries.PartI.Ch03.gaussianBinom_self,
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
            (Nat.lt_succ_self N),
          show ((N : ℤ) + 1 - ((N + 1 : ℕ) : ℤ)).toNat = 0 by
            push_cast; omega]
        ring
      · rw [RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N + 1 < l + 1 by omega),
            RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N < l + 1 by omega),
            RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N < l by omega)]
        ring

/-- Upper q-Pascal with the Gaussian coefficient zero-extended to every
integer lower index. -/
private theorem gaussianZ_upper (q : ℂ) (N : ℕ) (k : ℤ) :
    gaussianZ q (N + 1) k =
      q ^ k.toNat * gaussianZ q N k + gaussianZ q N (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · unfold gaussianZ
    rw [RNotesQseries.PartII.Ch07.gBz_neg q (N + 1) k hk,
      RNotesQseries.PartII.Ch07.gBz_neg q N k hk,
      RNotesQseries.PartII.Ch07.gBz_neg q N (k - 1) (by omega)]
    ring
  · subst hk
    rw [gaussianZ_zero_right, gaussianZ_zero_right]
    unfold gaussianZ
    rw [RNotesQseries.PartII.Ch07.gBz_neg q N ((0 : ℤ) - 1)
      (by norm_num)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) :=
      ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hm : 1 ≤ m := by exact_mod_cast hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    unfold gaussianZ
    rw [Int.toNat_natCast,
      show ((l + 1 : ℕ) : ℤ) - 1 = ((l : ℕ) : ℤ) by push_cast; ring,
      RNotesQseries.PartII.Ch07.gBz_natCast,
      RNotesQseries.PartII.Ch07.gBz_natCast,
      RNotesQseries.PartII.Ch07.gBz_natCast]
    by_cases hln : l + 1 ≤ N
    · exact RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt q N l
        (by omega)
    · by_cases hnl : N = l
      · rw [← hnl,
          RNotesQseries.PartI.Ch03.gaussianBinom_self,
          RNotesQseries.PartI.Ch03.gaussianBinom_self,
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
            (Nat.lt_succ_self N)]
        ring
      · rw [RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N + 1 < l + 1 by omega),
            RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N < l + 1 by omega),
            RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N < l by omega)]
        ring

private theorem gaussianZ_symm (q : ℂ) (N : ℕ) (k : ℤ) :
    gaussianZ q N k = gaussianZ q N ((N : ℤ) - k) := by
  by_cases h0 : 0 ≤ k
  · by_cases hN : k ≤ (N : ℤ)
    · unfold gaussianZ
      rw [RNotesQseries.PartII.Ch07.gBz_eq q N k h0 hN,
        RNotesQseries.PartII.Ch07.gBz_eq q N ((N : ℤ) - k)
          (by omega) (by omega)]
      have hkNat : k.toNat ≤ N := by omega
      have hcomp : ((N : ℤ) - k).toNat = N - k.toNat := by omega
      rw [hcomp]
      exact Upstream.gaussianBinomial_symm q N k.toNat hkNat
    · rw [show gaussianZ q N k = 0 by
            unfold gaussianZ
            exact RNotesQseries.PartII.Ch07.gBz_gt q N k (by omega),
          show gaussianZ q N ((N : ℤ) - k) = 0 by
            unfold gaussianZ
            exact RNotesQseries.PartII.Ch07.gBz_neg q N _ (by omega)]
  · rw [show gaussianZ q N k = 0 by
          unfold gaussianZ
          exact RNotesQseries.PartII.Ch07.gBz_neg q N k (by omega),
        show gaussianZ q N ((N : ℤ) - k) = 0 by
          unfold gaussianZ
          exact RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)]


private theorem gz_neg (Q : ℂ) (N : ℕ) (k : ℤ) (hk : k < 0) :
    gaussianZ Q N k = 0 :=
  RNotesQseries.PartII.Ch07.gBz_neg Q N k hk

private theorem gz_gt (Q : ℂ) (N : ℕ) (k : ℤ) (hk : (N : ℤ) < k) :
    gaussianZ Q N k = 0 :=
  RNotesQseries.PartII.Ch07.gBz_gt Q N k hk

private theorem sign_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [show -k = (-1 : ℤ) * k by ring, zpow_mul]
  norm_num

private theorem sign_abs (k : ℤ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ k.natAbs := by
  by_cases hk : 0 ≤ k
  · have he : k = (k.natAbs : ℤ) := by omega
    calc
      _ = (-1 : ℂ) ^ (k.natAbs : ℤ) := congrArg (fun j : ℤ => (-1 : ℂ) ^ j) he
      _ = _ := zpow_natCast _ _
  · have he : k = -(k.natAbs : ℤ) := by omega
    calc
      _ = (-1 : ℂ) ^ (-(k.natAbs : ℤ)) :=
        congrArg (fun j : ℤ => (-1 : ℂ) ^ j) he
      _ = _ := by rw [sign_neg, zpow_natCast]

private theorem abs_sq_cast (k : ℤ) : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by
  push_cast
  rw [sq_abs]

private theorem nat_le_square (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ n => nlinarith [Nat.zero_le n]

private theorem norm_pow_disk (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm

private theorem norm_mul_power_disk (a Q : ℂ) (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1)
    (n : ℕ) : ‖a * Q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg a)
    (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt ha

private theorem poch_bridge (a q : ℂ) (n : ℕ) :
    poch a q n = Upstream.finiteQPoch a q n :=
  (finiteQPoch_eq_prod_range a q n).symm

/-! Finite certificate: sum_k (-1)^k Q^(k^2) [2n,n-k]_Q
is (Q;Q^2)_n. All integer sums in this section have finite support. -/

private def w (Q : ℂ) (d k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * Q ^ (k ^ 2 + d * k)

private theorem w_succ (Q : ℂ) (hQ0 : Q ≠ 0) (d k : ℤ) :
    w Q d (k + 1) = -(Q ^ (d + 1)) * w Q (d + 2) k := by
  have hs : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    ring
  unfold w
  rw [hs, show (k + 1) ^ 2 + d * (k + 1) =
    (k ^ 2 + (d + 2) * k) + (d + 1) by ring,
    zpow_add₀ hQ0 (k ^ 2 + (d + 2) * k) (d + 1)]
  ring

private theorem w_neg (Q : ℂ) (d k : ℤ) :
    w Q d (-k) = w Q (-d) k := by
  unfold w
  rw [sign_neg, show (-k) ^ 2 + d * (-k) = k ^ 2 + (-d) * k by ring]

private theorem w_move (Q : ℂ) (hQ0 : Q ≠ 0) (d k e f g : ℤ)
    (he : d * k + e = g * k + f) :
    w Q d k * Q ^ e = Q ^ f * w Q g k := by
  unfold w
  calc
    _ = (-1 : ℂ) ^ k * Q ^ (k ^ 2 + d * k + e) := by
      rw [zpow_add₀ hQ0 (k ^ 2 + d * k) e]
      ring
    _ = (-1 : ℂ) ^ k * Q ^ (k ^ 2 + g * k + f) := by
      rw [show k ^ 2 + d * k + e = k ^ 2 + g * k + f by linarith only [he]]
    _ = _ := by
      rw [zpow_add₀ hQ0 (k ^ 2 + g * k) f]
      ring

private theorem pow_toNat (Q : ℂ) (m : ℤ) (hm : 0 ≤ m) :
    Q ^ m.toNat = Q ^ m := by
  rw [← zpow_natCast Q m.toNat, Int.toNat_of_nonneg hm]

private def ft (Q : ℂ) (d : ℤ) (N : ℕ) (r k : ℤ) : ℂ :=
  w Q d k * gaussianZ Q N (r - k)

private def F (Q : ℂ) (d : ℤ) (N : ℕ) (r : ℤ) : ℂ :=
  ∑' k : ℤ, ft Q d N r k

private theorem ft_summable (Q : ℂ) (d : ℤ) (N : ℕ) (r : ℤ) :
    Summable (ft Q d N r) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (r - (N : ℤ)) r)
  intro k hk
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  unfold ft
  by_cases hl : r - (N : ℤ) ≤ k
  · rw [gz_neg Q N (r - k) (by omega), mul_zero]
  · rw [gz_gt Q N (r - k) (by omega), mul_zero]

private theorem ft_upper (Q : ℂ) (hQ0 : Q ≠ 0) (d : ℤ) (N : ℕ) (r k : ℤ) :
    ft Q d (N + 1) r k = Q ^ r * ft Q (d - 1) N r k + ft Q d N (r - 1) k := by
  unfold ft
  rw [gaussianZ_upper Q N (r - k),
    show r - k - 1 = r - 1 - k by ring]
  by_cases hk : 0 ≤ r - k
  · have hw : w Q d k * Q ^ (r - k).toNat = Q ^ r * w Q (d - 1) k := by
      rw [pow_toNat Q (r - k) hk]
      exact w_move Q hQ0 d k (r - k) r (d - 1) (by ring)
    rw [mul_add, ← mul_assoc, hw]
    ring
  · rw [gz_neg Q N (r - k) (by omega)]
    ring

private theorem ft_lower (Q : ℂ) (hQ0 : Q ≠ 0) (d : ℤ) (N : ℕ) (r k : ℤ) :
    ft Q d (N + 1) r k = ft Q d N r k +
      Q ^ ((N : ℤ) + 1 - r) * ft Q (d + 1) N (r - 1) k := by
  unfold ft
  rw [gaussianZ_lower Q N (r - k),
    show r - k - 1 = r - 1 - k by ring]
  by_cases hk : 0 ≤ (N : ℤ) + 1 - (r - k)
  · have hw : w Q d k * Q ^ ((N : ℤ) + 1 - (r - k)).toNat =
        Q ^ ((N : ℤ) + 1 - r) * w Q (d + 1) k := by
      rw [pow_toNat Q _ hk]
      exact w_move Q hQ0 d k ((N : ℤ) + 1 - (r - k)) ((N : ℤ) + 1 - r)
        (d + 1) (by ring)
    rw [mul_add]
    calc
      _ = w Q d k * gaussianZ Q N (r - k) +
          (w Q d k * Q ^ ((N : ℤ) + 1 - (r - k)).toNat) *
            gaussianZ Q N (r - 1 - k) := by ring
      _ = _ := by rw [hw]; ring
  · rw [gz_gt Q N (r - 1 - k) (by omega)]
    ring

private theorem F_upper (Q : ℂ) (hQ0 : Q ≠ 0) (d : ℤ) (N : ℕ) (r : ℤ) :
    F Q d (N + 1) r = Q ^ r * F Q (d - 1) N r + F Q d N (r - 1) := by
  calc
    _ = ∑' k : ℤ, (Q ^ r * ft Q (d - 1) N r k + ft Q d N (r - 1) k) :=
      tsum_congr (ft_upper Q hQ0 d N r)
    _ = _ := by
      rw [((ft_summable Q (d - 1) N r).mul_left _).tsum_add
        (ft_summable Q d N (r - 1)), tsum_mul_left]
      all_goals rfl

private theorem F_lower (Q : ℂ) (hQ0 : Q ≠ 0) (d : ℤ) (N : ℕ) (r : ℤ) :
    F Q d (N + 1) r = F Q d N r +
      Q ^ ((N : ℤ) + 1 - r) * F Q (d + 1) N (r - 1) := by
  calc
    _ = ∑' k : ℤ, (ft Q d N r k +
        Q ^ ((N : ℤ) + 1 - r) * ft Q (d + 1) N (r - 1) k) :=
      tsum_congr (ft_lower Q hQ0 d N r)
    _ = _ := by
      rw [(ft_summable Q d N r).tsum_add
        ((ft_summable Q (d + 1) N (r - 1)).mul_left _), tsum_mul_left]
      all_goals rfl

private theorem F_shift (Q : ℂ) (hQ0 : Q ≠ 0) (d : ℤ) (N : ℕ) (r : ℤ) :
    F Q d N r = -(Q ^ (d + 1)) * F Q (d + 2) N (r - 1) := by
  calc
    _ = ∑' k : ℤ, ft Q d N r (k + 1) := by
      exact ((Equiv.addRight (1 : ℤ)).tsum_eq (ft Q d N r)).symm
    _ = ∑' k : ℤ, -(Q ^ (d + 1)) * ft Q (d + 2) N (r - 1) k := by
      apply tsum_congr
      intro k
      unfold ft
      rw [w_succ Q hQ0, show r - (k + 1) = r - 1 - k by ring]
      ring
    _ = _ := by rw [tsum_mul_left] <;> rfl

private theorem F_reflect (Q : ℂ) (d : ℤ) (N : ℕ) (r : ℤ) :
    F Q d N r = F Q (-d) N ((N : ℤ) - r) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun k => -k
      invFun := fun k => -k
      left_inv := fun k => neg_neg k
      right_inv := fun k => neg_neg k }
  calc
    _ = ∑' k : ℤ, ft Q d N r (-k) := by
      exact (e.tsum_eq (ft Q d N r)).symm
    _ = _ := by
      unfold F
      apply tsum_congr
      intro k
      unfold ft
      rw [w_neg, gaussianZ_symm Q N (r - -k),
        show (N : ℤ) - (r - -k) = (N : ℤ) - r - k by ring]

private theorem F_shift_neg_one (Q : ℂ) (hQ0 : Q ≠ 0) (N : ℕ) (r : ℤ) :
    F Q (-1) N r = -F Q 1 N (r - 1) := by
  simpa only [show (-1 : ℤ) + 1 = 0 by norm_num,
    show (-1 : ℤ) + 2 = 1 by norm_num, zpow_zero, neg_one_mul] using
    F_shift Q hQ0 (-1) N r

private theorem F_anti (Q : ℂ) (hQ0 : Q ≠ 0) (N : ℕ) (r : ℤ) :
    F Q 1 N r = -F Q 1 N ((N : ℤ) - r - 1) := by
  calc
    _ = F Q (-1) N ((N : ℤ) - r) := F_reflect Q 1 N r
    _ = _ := F_shift_neg_one Q hQ0 N ((N : ℤ) - r)

private theorem F_upper_zero (Q : ℂ) (hQ0 : Q ≠ 0) (N : ℕ) (r : ℤ) :
    F Q 0 (N + 1) r = F Q 0 N (r - 1) - Q ^ r * F Q 1 N (r - 1) := by
  have H := F_upper Q hQ0 0 N r
  change F Q 0 (N + 1) r = Q ^ r * F Q (-1) N r + F Q 0 N (r - 1) at H
  rw [F_shift_neg_one Q hQ0] at H
  calc
    _ = Q ^ r * (-F Q 1 N (r - 1)) + F Q 0 N (r - 1) := H
    _ = _ := by ring

private theorem F_zero (Q : ℂ) (d : ℤ) : F Q d 0 0 = 1 := by
  unfold F
  rw [tsum_eq_single (0 : ℤ)]
  · simp [ft, w, gaussianZ_zero_right]
  · intro k hk
    unfold ft
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [gz_gt Q 0 (0 - k) (by omega), mul_zero]
    · rw [gz_neg Q 0 (0 - k) (by omega), mul_zero]

private theorem central (Q : ℂ) (hQ0 : Q ≠ 0) (n : ℕ) :
    F Q 0 (2 * n) (n : ℤ) = Upstream.finiteQPoch Q (Q ^ 2) n ∧
    F Q 1 (2 * n) (n : ℤ) =
      Q ^ (n : ℤ) * Upstream.finiteQPoch Q (Q ^ 2) n := by
  induction n with
  | zero =>
    constructor <;> simp only [Nat.mul_zero, Nat.cast_zero, zpow_zero,
      one_mul, Upstream.finiteQPoch_zero, F_zero]
  | succ n ih =>
    let A : ℂ := Upstream.finiteQPoch Q (Q ^ 2) n
    let B : ℂ := (1 - Q * (Q ^ 2) ^ n) * A
    have hA : F Q 0 (2 * n) (n : ℤ) = A := ih.1
    have h1 : F Q 1 (2 * n) (n : ℤ) = Q ^ (n : ℤ) * A := ih.2
    have hprod : Q ^ ((n : ℤ) + 1) * Q ^ (n : ℤ) = Q * (Q ^ 2) ^ n := by
      rw [← zpow_add₀ hQ0,
        show (n : ℤ) + 1 + (n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_succ' Q (2 * n), pow_mul Q 2 n]
    have hneg : F Q 1 (2 * n) ((n : ℤ) - 1) = -(Q ^ (n : ℤ) * A) := by
      rw [F_anti Q hQ0 (2 * n) ((n : ℤ) - 1),
        show ((2 * n : ℕ) : ℤ) - ((n : ℤ) - 1) - 1 = (n : ℤ) by push_cast; ring,
        h1]
    have hB : F Q 0 (2 * n + 1) (n : ℤ) = B := by
      have H := F_lower Q hQ0 0 (2 * n) (n : ℤ)
      rw [show ((2 * n : ℕ) : ℤ) + 1 - (n : ℤ) = (n : ℤ) + 1 by
        push_cast; ring] at H
      change F Q 0 (2 * n + 1) (n : ℤ) = F Q 0 (2 * n) (n : ℤ) +
        Q ^ ((n : ℤ) + 1) * F Q 1 (2 * n) ((n : ℤ) - 1) at H
      rw [hA, hneg] at H
      calc
        _ = A + Q ^ ((n : ℤ) + 1) * -(Q ^ (n : ℤ) * A) := H
        _ = A - (Q ^ ((n : ℤ) + 1) * Q ^ (n : ℤ)) * A := by ring
        _ = _ := by rw [hprod]; dsimp [B]; ring
    have hz : F Q 1 (2 * n + 1) (n : ℤ) = 0 := by
      have H := F_anti Q hQ0 (2 * n + 1) (n : ℤ)
      rw [show ((2 * n + 1 : ℕ) : ℤ) - (n : ℤ) - 1 = (n : ℤ) by
        push_cast; ring] at H
      linear_combination (1 / 2 : ℂ) * H
    have hAnew : F Q 0 (2 * (n + 1)) ((n : ℤ) + 1) = B := by
      have H := F_upper_zero Q hQ0 (2 * n + 1) ((n : ℤ) + 1)
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
        add_sub_cancel_right, hB, hz, mul_zero, sub_zero] at H
      exact H
    have hreflect : F Q 0 (2 * n + 1) ((n : ℤ) + 1) = B := by
      have H := F_reflect Q 0 (2 * n + 1) ((n : ℤ) + 1)
      rw [show ((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) + 1) = (n : ℤ) by
        push_cast; ring] at H
      exact H.trans hB
    have h1new : F Q 1 (2 * (n + 1)) ((n : ℤ) + 1) =
        Q ^ ((n : ℤ) + 1) * B := by
      have H := F_upper Q hQ0 1 (2 * n + 1) ((n : ℤ) + 1)
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
        add_sub_cancel_right] at H
      change F Q 1 (2 * (n + 1)) ((n : ℤ) + 1) =
        Q ^ ((n : ℤ) + 1) * F Q 0 (2 * n + 1) ((n : ℤ) + 1) +
          F Q 1 (2 * n + 1) (n : ℤ) at H
      rw [hreflect, hz, add_zero] at H
      exact H
    have hpoch : Upstream.finiteQPoch Q (Q ^ 2) (n + 1) = B := by
      rw [Upstream.finiteQPoch_succ Q (Q ^ 2) n]
      dsimp [A, B]
      ring
    constructor
    · simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, hpoch] using hAnew
    · simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, hpoch] using h1new

/-! Slater (25), by the bilateral finite Bailey kernel. -/

private def W (q : ℂ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * (q ^ 2) ^ (k.natAbs ^ 2)

private def eW (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2)

private def Sterm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n * eW q n /
    Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

private theorem W_eq_w (q : ℂ) (k : ℤ) : W q k = w (q ^ 2) 0 k := by
  unfold W w
  rw [zero_mul, add_zero, ← abs_sq_cast k, zpow_natCast]

private theorem W_mul_eW (q : ℂ) (k : ℤ) :
    W q k * eW q k.natAbs = (q ^ 3) ^ (k ^ 2) := by
  let m := k.natAbs
  have hs : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have he : (q ^ 2) ^ (m ^ 2) * q ^ (m ^ 2) = (q ^ 3) ^ (m ^ 2) := by
    rw [← mul_pow]
    congr 1 <;> ring
  unfold W eW
  rw [sign_abs k, ← abs_sq_cast k, zpow_natCast]
  change ((-1 : ℂ) ^ m * (q ^ 2) ^ (m ^ 2)) *
      ((-1 : ℂ) ^ m * q ^ (m ^ 2)) = (q ^ 3) ^ (m ^ 2)
  calc
    _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((q ^ 2) ^ (m ^ 2) * q ^ (m ^ 2)) := by ring
    _ = _ := by rw [hs, he, one_mul]

private theorem norm_W (q : ℂ) (hq : ‖q‖ < 1) (k : ℤ) :
    ‖W q k‖ ≤ ‖q‖ ^ k.natAbs := by
  simp only [W, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_pow, ← pow_mul]
  apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
  have h := nat_le_square k.natAbs
  omega

private theorem norm_eW (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖eW q n‖ ≤ ‖q‖ ^ n := by
  simp only [eW, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (nat_le_square n)

private theorem central_gaussian (Q : ℂ) (n : ℕ) (k : ℤ) (hk : k.natAbs ≤ n) :
    gaussianZ Q (2 * n) ((n : ℤ) - k) =
      Upstream.gaussianBinomial Q (2 * n) (n - k.natAbs) := by
  by_cases h0 : 0 ≤ k
  · rw [show (n : ℤ) - k = ((n - k.natAbs : ℕ) : ℤ) by omega]
    exact RNotesQseries.PartII.Ch07.gBz_natCast Q (2 * n) (n - k.natAbs)
  · rw [gaussianZ_symm Q (2 * n) ((n : ℤ) - k),
      show ((2 * n : ℕ) : ℤ) - ((n : ℤ) - k) =
        ((n - k.natAbs : ℕ) : ℤ) by push_cast; omega]
    exact RNotesQseries.PartII.Ch07.gBz_natCast Q (2 * n) (n - k.natAbs)

private theorem central_gaussian_zero (Q : ℂ) (n : ℕ) (k : ℤ)
    (hk : ¬ k.natAbs ≤ n) :
    gaussianZ Q (2 * n) ((n : ℤ) - k) = 0 := by
  by_cases h0 : 0 ≤ k
  · exact gz_neg Q (2 * n) _ (by omega)
  · exact gz_gt Q (2 * n) _ (by omega)

private def K (q : ℂ) (n : ℕ) (k : ℤ) : ℂ :=
  if k.natAbs ≤ n then
    W q k * Upstream.finiteQPoch q (q ^ 2) n * eW q n /
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k.natAbs) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n + k.natAbs))
  else 0

private theorem K_cleared (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (k : ℤ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) * K q n k =
      (Upstream.finiteQPoch q (q ^ 2) n * eW q n) * ft (q ^ 2) 0 (2 * n) (n : ℤ) k := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  by_cases hk : k.natAbs ≤ n
  · have hprod :
        Upstream.gaussianBinomial (q ^ 2) (2 * n) (n - k.natAbs) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k.natAbs) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n + k.natAbs) =
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) := by
      have H := Upstream.gaussianBinomial_mul_finiteQPochhammer
        (q ^ 2) (2 * n) (n - k.natAbs) (by omega)
      simpa only [RNotesQseries.qPoch_q_eq_qPochhammer,
        show 2 * n - (n - k.natAbs) = n + k.natAbs by omega] using H
    have hL := finiteEulerPochhammer_ne_zero (q ^ 2) hQ (n - k.natAbs)
    have hR := finiteEulerPochhammer_ne_zero (q ^ 2) hQ (n + k.natAbs)
    rw [K, if_pos hk, W_eq_w, ft, central_gaussian _ _ _ hk, ← hprod]
    field_simp [hL, hR] <;> ring
  · rw [K, if_neg hk, ft, central_gaussian_zero _ _ _ hk]
    ring

private theorem E_even (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) =
      Upstream.finiteQPoch (q ^ 2) (q ^ 4) n *
        Upstream.finiteQPoch (q ^ 4) (q ^ 4) n := by
  have hs : (q ^ 2) ^ 2 = q ^ 4 := by ring
  have hm : q ^ 2 * q ^ 2 = q ^ 4 := by ring
  have h := finiteQPoch_even_odd (q ^ 2) (q ^ 2) n
  rw [hs] at h
  try rw [hm] at h
  exact h

private theorem K_row (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (∑' k : ℤ, K q n k) = Sterm q n := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have h4 := norm_pow_disk q hq 4 (by norm_num)
  have hE := finiteEulerPochhammer_ne_zero (q ^ 2) hQ (2 * n)
  have hD := finiteEulerPochhammer_ne_zero (q ^ 4) h4 n
  have hc : F (q ^ 2) 0 (2 * n) (n : ℤ) = Upstream.finiteQPoch (q ^ 2) (q ^ 4) n := by
    have h := (central (q ^ 2) (pow_ne_zero 2 hq0) n).1
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    exact h
  apply mul_left_cancel₀ hE
  calc
    _ = ∑' k : ℤ, Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) * K q n k := by
      rw [tsum_mul_left]
    _ = ∑' k : ℤ, (Upstream.finiteQPoch q (q ^ 2) n * eW q n) *
        ft (q ^ 2) 0 (2 * n) (n : ℤ) k := tsum_congr (K_cleared q hq n)
    _ = (Upstream.finiteQPoch q (q ^ 2) n * eW q n) *
          F (q ^ 2) 0 (2 * n) (n : ℤ) := by rw [tsum_mul_left] <;> rfl
    _ = _ := by
      rw [hc, E_even q n, Sterm]
      field_simp [hD] <;> ring

private theorem geom_int (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℤ => ‖q‖ ^ k.natAbs) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  apply Summable.of_nat_of_neg_add_one
  · simpa using hg
  · have H := hg.mul_right ‖q‖
    convert H using 1 <;> (try rfl)

private theorem K_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℤ => K q p.1 p.2) := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  obtain ⟨C, hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (q ^ 2) (q ^ 2) hQ (eulerPochhammerInfinity_ne_zero (q ^ 2) hQ)
  obtain ⟨D, hD⟩ := Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hQ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hm : Summable (fun p : ℕ × ℤ =>
      (D * (C * C)) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2.natAbs)) :=
    (hg.mul_of_nonneg (geom_int q hq) (fun _ => by positivity)
      (fun _ => by positivity)).mul_left _
  apply hm.of_norm_bounded
  rintro ⟨n,k⟩
  by_cases hk : k.natAbs ≤ n
  · rw [K, if_pos hk, div_eq_mul_inv, mul_inv_rev]
    simp only [norm_mul]
    calc
      _ ≤ ‖q‖ ^ k.natAbs * D * ‖q‖ ^ n * (C * C) := by
        gcongr <;> first
          | exact norm_W q hq k
          | exact hD n
          | exact norm_eW q hq n
          | exact hC (n + k.natAbs)
          | exact hC (n - k.natAbs)
          | positivity
      _ = _ := by ring
  · rw [K, if_neg hk, norm_zero]
    positivity

private def ga (q : ℂ) (m : ℕ) : ℂ := (-1 / q) * (q ^ 2) ^ m
private def gb (q : ℂ) (m : ℕ) : ℂ := (q ^ 2) ^ (2 * m)

private theorem ga_ne (q : ℂ) (hq0 : q ≠ 0) (m : ℕ) : ga q m ≠ 0 := by
  unfold ga
  exact mul_ne_zero (div_ne_zero (by norm_num) hq0) (pow_ne_zero _ (pow_ne_zero 2 hq0))

private theorem ga_param (q : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    -gb q m / ga q m = q * (q ^ 2) ^ m := by
  unfold gb ga
  rw [show 2 * m = m + m by omega, pow_add]
  field_simp [hq0, pow_ne_zero m (pow_ne_zero 2 hq0)] <;> ring

private theorem ga_product (q : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    -ga q m * (q ^ 2) = q * (q ^ 2) ^ m := by
  unfold ga
  field_simp [hq0] <;> ring

private theorem eW_euler (q : ℂ) (hq0 : q ≠ 0) (s : ℕ) :
    eW q s = (-1 / q) ^ s * (q ^ 2) ^ RNotesQseries.triangular s := by
  have hp : (q ^ 2) ^ RNotesQseries.triangular s = q ^ (s ^ 2 + s) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
    congr 1
    ring
  unfold eW
  rw [hp, div_pow, pow_add q (s ^ 2) s]
  field_simp [pow_ne_zero s hq0] <;> ring

private theorem eW_shift (q : ℂ) (hq0 : q ≠ 0) (m s : ℕ) :
    eW q (s + m) = eW q m * (ga q m ^ s * (q ^ 2) ^ RNotesQseries.triangular s) := by
  calc
    _ = eW q m * eW q s * ((q ^ 2) ^ m) ^ s := by
      unfold eW
      rw [pow_add (-1 : ℂ) s m,
        show (s + m) ^ 2 = m ^ 2 + s ^ 2 + 2 * (m * s) by ring,
        pow_add q (m ^ 2 + s ^ 2) (2 * (m * s)), pow_add q (m ^ 2) (s ^ 2),
        ← pow_mul (q ^ 2) m s, ← pow_mul q 2 (m * s)]
      ring
    _ = _ := by rw [eW_euler q hq0 s, ga, mul_pow]; ring

private theorem gb_disk (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    ‖gb q m * (q ^ 2)‖ < 1 := by
  unfold gb
  rw [← pow_succ, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (norm_pow_disk q hq 2 (by norm_num)) (by omega)

private theorem K_shift (q : ℂ) (hq0 : q ≠ 0) (k : ℤ) (s : ℕ) :
    K q (s + k.natAbs) k =
      (W q k * Upstream.finiteQPoch q (q ^ 2) k.natAbs * eW q k.natAbs /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * k.natAbs)) *
      Entry_1_3_2.literalTerm (ga q k.natAbs) (gb q k.natAbs) (q ^ 2) s := by
  let m := k.natAbs
  have hp : Upstream.finiteQPoch q (q ^ 2) (s + m) =
      Upstream.finiteQPoch q (q ^ 2) m *
        Upstream.finiteQPoch (q * (q ^ 2) ^ m) (q ^ 2) s := by
    rw [Nat.add_comm s m, finiteQPoch_add]
  have he : Upstream.finiteQPoch (q ^ 2) (q ^ 2) (s + m + m) =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * m) *
        Upstream.finiteQPoch (gb q m * q ^ 2) (q ^ 2) s := by
    rw [show s + m + m = 2 * m + s by omega, finiteQPoch_add]
    have hh : q ^ 2 * (q ^ 2) ^ (2 * m) = gb q m * q ^ 2 := by unfold gb; ring
    rw [hh]
  change K q (s + m) k =
      (W q k * Upstream.finiteQPoch q (q ^ 2) m * eW q m /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * m)) *
      Entry_1_3_2.literalTerm (ga q m) (gb q m) (q ^ 2) s
  unfold K
  change (if m ≤ s + m then
      W q k * Upstream.finiteQPoch q (q ^ 2) (s + m) * eW q (s + m) /
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (s + m - m) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (s + m + m)) else 0) = _
  rw [if_pos (by omega : m ≤ s + m), show s + m - m = s by omega,
    hp, he, eW_shift q hq0 m s]
  unfold Entry_1_3_2.literalTerm
  rw [ga_param q hq0 m]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem K_column (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℤ)
    (hs : Summable (fun n : ℕ => K q n k)) :
    (∑' n : ℕ, K q n k) =
      (qPochhammerInfinity q (q ^ 2) / qPochhammerInfinity (q ^ 2) (q ^ 2)) *
        (q ^ 3) ^ (k ^ 2) := by
  let m := k.natAbs
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have hden : Entry_1_3_2.DenominatorAdmissible (gb q m) (q ^ 2) :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ (gb_disk q hq m) hQ
  have hval := (Entry_1_3_2.regularLocus (ga q m) (gb q m) (q ^ 2)
    ⟨hQ, ga_ne q hq0 m, hden⟩).2
  change (∑' s : ℕ, Entry_1_3_2.literalTerm (ga q m) (gb q m) (q ^ 2) s) =
    qPochhammerInfinity (-ga q m * q ^ 2) (q ^ 2) /
      qPochhammerInfinity (gb q m * q ^ 2) (q ^ 2) at hval
  rw [ga_product q hq0 m] at hval
  have hzero : (∑ i ∈ Finset.range m, K q i k) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h : i < m := Finset.mem_range.mp hi
    have hn : ¬ k.natAbs ≤ i := by change ¬ m ≤ i; omega
    rw [K, if_neg hn]
  have htail := hs.sum_add_tsum_nat_add m
  rw [hzero, zero_add] at htail
  have hO := qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2) hQ m
  have hE : qPochhammerInfinity (q ^ 2) (q ^ 2) =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * m) *
        qPochhammerInfinity (gb q m * q ^ 2) (q ^ 2) := by
    have H := qPochhammerInfinity_eq_finite_mul_shift (q ^ 2) (q ^ 2) hQ (2 * m)
    have hh : q ^ 2 * (q ^ 2) ^ (2 * m) = gb q m * q ^ 2 := by unfold gb; ring
    rw [hh] at H
    exact H
  calc
    _ = ∑' s : ℕ, K q (s + m) k := htail.symm
    _ = ∑' s : ℕ,
        (W q k * Upstream.finiteQPoch q (q ^ 2) m * eW q m /
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * m)) *
        Entry_1_3_2.literalTerm (ga q m) (gb q m) (q ^ 2) s :=
      tsum_congr (K_shift q hq0 k)
    _ = (W q k * Upstream.finiteQPoch q (q ^ 2) m * eW q m /
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * m)) *
        (qPochhammerInfinity (q * (q ^ 2) ^ m) (q ^ 2) /
          qPochhammerInfinity (gb q m * q ^ 2) (q ^ 2)) := by
      rw [tsum_mul_left, hval]
    _ = (qPochhammerInfinity q (q ^ 2) / qPochhammerInfinity (q ^ 2) (q ^ 2)) *
        (W q k * eW q m) := by
      rw [hO, hE]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      exact congrArg (fun z : ℂ =>
        (qPochhammerInfinity q (q ^ 2) / qPochhammerInfinity (q ^ 2) (q ^ 2)) * z)
        (W_mul_eW q k)

private theorem slater25 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℕ, Sterm q n) =
      (qPochhammerInfinity q (q ^ 2) / qPochhammerInfinity (q ^ 2) (q ^ 2)) * phi (q ^ 3) := by
  have hs := K_summable q hq
  calc
    _ = ∑' n : ℕ, ∑' k : ℤ, K q n k :=
      tsum_congr fun n => (K_row q hq hq0 n).symm
    _ = ∑' k : ℤ, ∑' n : ℕ, K q n k := hs.tsum_comm.symm
    _ = ∑' k : ℤ,
        (qPochhammerInfinity q (q ^ 2) / qPochhammerInfinity (q ^ 2) (q ^ 2)) *
          (q ^ 3) ^ (k ^ 2) :=
      tsum_congr fun k => K_column q hq hq0 k (hs.prod_symm.prod_factor k)
    _ = _ := by rw [tsum_mul_left] <;> rfl

/-! Confluent Heine with a=-q, c=z=q, base q^2. -/

private def Lterm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ n /
    (Upstream.finiteQPoch q (q ^ 2) n * Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)

private theorem Lterm_eq_source (q : ℂ) (n : ℕ) :
    Lterm q n = poch (-q) (q ^ 2) n * q ^ n / poch q q (2 * n) := by
  rw [poch_bridge (-q) (q ^ 2) n, poch_bridge q q (2 * n),
    finiteQPoch_even_odd q q n]
  have h : q * q = q ^ 2 := by ring
  rw [h]
  rfl

private def H (q : ℂ) (m n : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1 / q) m *
    qBinomialTerm (-q) (q ^ 2) (q * (q ^ 2) ^ m) n

private theorem H_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ => H q p.1 p.2) := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have hEuler := Entry_1_4_8.eulerParameterSeries_summable (q ^ 2) (-1 / q) hQ
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound (-q) (q ^ 2) hQ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hgeom : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hm : Summable (fun p : ℕ × ℕ =>
      ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1 / q) p.1‖ * (C * ‖q‖ ^ p.2)) :=
    hEuler.norm.mul_of_nonneg hgeom (fun _ => norm_nonneg _) (fun _ => by positivity)
  apply hm.of_norm_bounded
  rintro ⟨m,n⟩
  have hz : ‖q * (q ^ 2) ^ m‖ ≤ ‖q‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg q)
      (pow_le_one₀ (norm_nonneg _) hQ.le)
  have hp : ‖q * (q ^ 2) ^ m‖ ^ n ≤ ‖q‖ ^ n :=
    pow_le_pow_left₀ (norm_nonneg _) hz n
  simp only [norm_mul, norm_pow] at hp
  simp only [H, norm_mul, qBinomialTerm, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hC n) hp
      (by positivity : 0 ≤ (‖q‖ * (‖q‖ ^ 2) ^ m) ^ n) hC0) (norm_nonneg _)

private theorem H_swap_weight (q : ℂ) (m n : ℕ) :
    H q m n = qBinomialTerm (-q) (q ^ 2) q n *
      Entry_1_4_6.eulerParameterTerm (q ^ 2) ((-1 / q) * (q ^ 2) ^ n) m := by
  unfold H qBinomialTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow q ((q ^ 2) ^ m) n, mul_pow (-1 / q) ((q ^ 2) ^ n) m,
    ← pow_mul (q ^ 2) m n, ← pow_mul (q ^ 2) n m,
    show n * m = m * n by ring]
  ring

private theorem H_col (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (∑' m : ℕ, H q m n) = qPochhammerInfinity q (q ^ 2) * Lterm q n := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have hp : -((-1 / q) * (q ^ 2) ^ n) * q ^ 2 = q * (q ^ 2) ^ n := by
    field_simp [hq0] <;> ring
  have hO := qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2) hQ n
  have hP := finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hQ n
  have hE := finiteEulerPochhammer_ne_zero (q ^ 2) hQ n
  calc
    _ = ∑' m : ℕ, qBinomialTerm (-q) (q ^ 2) q n *
        Entry_1_4_6.eulerParameterTerm (q ^ 2) ((-1 / q) * (q ^ 2) ^ n) m :=
      tsum_congr (fun m => H_swap_weight q m n)
    _ = qBinomialTerm (-q) (q ^ 2) q n *
        Entry_1_4_6.eulerParameterSeries (q ^ 2) ((-1 / q) * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm (-q) (q ^ 2) q n * qPochhammerInfinity (q * (q ^ 2) ^ n) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product _ _ hQ, hp]
    _ = _ := by
      rw [hO, Lterm, qBinomialTerm, qBinomialCoefficient]
      field_simp [hP, hE] <;> ring

private theorem H_row (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) :
    qPochhammerInfinity q (q ^ 2) * (∑' n : ℕ, H q m n) =
      qPochhammerInfinity (-(q ^ 2)) (q ^ 2) * Sterm q m := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have hz := norm_mul_power_disk q (q ^ 2) hq hQ m
  have hB : (-q) * (q * (q ^ 2) ^ m) = -(q ^ 2) * (q ^ 2) ^ m := by ring
  have hrow : (∑' n : ℕ, H q m n) =
      Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1 / q) m *
        (qPochhammerInfinity (-(q ^ 2) * (q ^ 2) ^ m) (q ^ 2) /
          qPochhammerInfinity (q * (q ^ 2) ^ m) (q ^ 2)) := by
    unfold H
    rw [tsum_mul_left]
    change Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1 / q) m *
        qBinomialSeries (-q) (q ^ 2) (q * (q ^ 2) ^ m) = _
    rw [qBinomialTheorem (-q) (q ^ 2) (q * (q ^ 2) ^ m) hQ hz, hB]
  have hO := qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2) hQ m
  have hM := qPochhammerInfinity_eq_finite_mul_shift (-(q ^ 2)) (q ^ 2) hQ m
  have hsplit : Upstream.finiteQPoch (q ^ 4) (q ^ 4) m =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) m *
        Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) m := by
    have hh := Entry_1_5_3.finiteSignPair_split (q ^ 2) m
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hh
    exact hh
  have hE := finiteEulerPochhammer_ne_zero (q ^ 2) hQ m
  have hN := finiteQPoch_ne_zero_of_norm_lt_one (-(q ^ 2)) (q ^ 2)
    (by simpa only [norm_neg] using hQ) hQ m
  have htail := qPochhammerInfinity_ne_zero_of_norm_lt_one (q * (q ^ 2) ^ m) (q ^ 2) hz hQ
  have hEuler : Entry_1_4_6.eulerParameterTerm (q ^ 2) (-1 / q) m =
      eW q m / Upstream.finiteQPoch (q ^ 2) (q ^ 2) m :=
    Entry_1_4_8.eulerCoefficient_eq_source (-1 : ℂ) q hq0 m
  rw [hrow, hO, hM, Sterm, hsplit, hEuler]
  field_simp [hE, hN, htail] <;> ring

private theorem heine_bridge (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) *
      (qPochhammerInfinity q (q ^ 2) * (∑' n : ℕ, Lterm q n)) =
        qPochhammerInfinity (-(q ^ 2)) (q ^ 2) * (∑' m : ℕ, Sterm q m) := by
  let O := qPochhammerInfinity q (q ^ 2)
  have hs := H_summable q hq
  calc
    _ = O * (∑' n : ℕ, O * Lterm q n) := by rw [tsum_mul_left]
    _ = O * (∑' n : ℕ, ∑' m : ℕ, H q m n) := by
      apply congrArg (fun z : ℂ => O * z)
      exact tsum_congr fun n => (H_col q hq hq0 n).symm
    _ = O * (∑' m : ℕ, ∑' n : ℕ, H q m n) :=
      congrArg (fun z : ℂ => O * z) hs.tsum_comm
    _ = ∑' m : ℕ, O * (∑' n : ℕ, H q m n) := by rw [tsum_mul_left]
    _ = ∑' m : ℕ, qPochhammerInfinity (-(q ^ 2)) (q ^ 2) * Sterm q m :=
      tsum_congr (H_row q hq hq0)
    _ = _ := by rw [tsum_mul_left]

/-! Product normalization. -/

private theorem phi_neg_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi (-q) = qPochhammerInfinity q (q ^ 2) *
      qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have hp : (-q) * (-q) = q ^ 2 := by ring
  rw [Entry_11_3_2_Proof.phi_eq_theta,
    ramanujanTheta_eq_thetaProduct (-q) (-q) (neg_ne_zero.mpr hq0)
      (neg_ne_zero.mpr hq0) (by rw [hp]; exact hQ)]
  simp only [ramanujanThetaProduct, neg_neg, hp]

private theorem J6_product (q : ℂ) (hq : ‖q‖ < 1) :
    J6 (-q) = qPochhammerInfinity (-(q ^ 2)) (q ^ 2) *
      qPochhammerInfinity q (q ^ 2) * phi (q ^ 3) := by
  let t : ℂ := -q
  have ht : ‖t‖ < 1 := by simpa only [t, norm_neg] using hq
  have ht3 := norm_pow_disk t ht 3 (by norm_num)
  have hneg := qPochhammerInfinity_ne_zero_of_norm_lt_one (-(t ^ 3)) (t ^ 3)
    (by simpa only [norm_neg] using ht3) ht3
  have hphi : phi (q ^ 3) =
      qPochhammerInfinity (t ^ 3) (t ^ 3) / qPochhammerInfinity (-(t ^ 3)) (t ^ 3) := by
    rw [Entry_11_3_2_Proof.phi_eq_theta]
    have H := Entry_1_4_9.phiNeg_eq_product_quotient (t ^ 3) ht3
    change ramanujanTheta (-(t ^ 3)) (-(t ^ 3)) = _ at H
    have hh : -(t ^ 3) = q ^ 3 := by dsimp [t]; ring
    simpa only [hh] using H
  have hthree : qPochhammerInfinity (-t) t =
      qPochhammerInfinity (-t) (t ^ 3) * qPochhammerInfinity (-(t ^ 2)) (t ^ 3) *
        qPochhammerInfinity (-(t ^ 3)) (t ^ 3) := by
    simpa only [show (-t) * t = -(t ^ 2) by ring, show (-t) * t ^ 2 = -(t ^ 3) by ring] using
      Entry_11_3_1.qPochhammerInfinity_residue_three (-t) t ht
  have htwo : qPochhammerInfinity (-t) t =
      qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity (-(q ^ 2)) (q ^ 2) := by
    have h1 : -t = q := by simp [t]
    have h2 : t ^ 2 = q ^ 2 := by dsimp [t]; ring
    have h3 : q * t = -(q ^ 2) := by dsimp [t]; ring
    calc
      qPochhammerInfinity (-t) t =
          qPochhammerInfinity (-t) (t ^ 2) *
            qPochhammerInfinity ((-t) * t) (t ^ 2) :=
        qPochhammerInfinity_even_odd (-t) t ht
      _ = qPochhammerInfinity q (q ^ 2) *
          qPochhammerInfinity (-(q ^ 2)) (q ^ 2) := by
        rw [h1, h2, h3]
  change J6 t = _
  calc
    _ = (qPochhammerInfinity (-t) (t ^ 3) * qPochhammerInfinity (-(t ^ 2)) (t ^ 3)) *
          qPochhammerInfinity (t ^ 3) (t ^ 3) := rfl
    _ = qPochhammerInfinity (-t) t * phi (q ^ 3) := by
      rw [hthree, hphi]
      field_simp [hneg] <;> ring
    _ = _ := by rw [htwo]; ring

/-- The exact entry, with the disk hypothesis still part of entry05. -/
theorem prove_entry05 (q : ℂ) : Entry_11_3.entry05 q := by
  unfold Entry_11_3.entry05
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    have hleft : (∑' n : ℕ, poch (-(0 : ℂ)) ((0 : ℂ) ^ 2) n *
        (0 : ℂ) ^ n / poch 0 0 (2 * n)) = 1 := by
      rw [tsum_eq_single 0]
      · simp [poch]
      · intro n hn
        simp [zero_pow hn]
    rw [hleft, Entry_11_3_2_Proof.phi_eq_theta]
    simp [J6, ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor]
  · have hQ := norm_pow_disk q hq 2 (by norm_num)
    have hO := qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hQ
    have hE := eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
    have hphi := phi_neg_product q hq hq0
    have hphi0 : phi (-q) ≠ 0 := by
      rw [hphi]
      exact mul_ne_zero (mul_ne_zero hO hO) hE
    have hsource : (∑' n : ℕ, poch (-q) (q ^ 2) n * q ^ n / poch q q (2 * n)) =
        ∑' n : ℕ, Lterm q n := tsum_congr fun n => (Lterm_eq_source q n).symm
    rw [hsource]
    apply (eq_div_iff hphi0).2
    calc
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (qPochhammerInfinity q (q ^ 2) *
            (qPochhammerInfinity q (q ^ 2) * (∑' n : ℕ, Lterm q n))) := by
        rw [hphi]
        ring
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (qPochhammerInfinity (-(q ^ 2)) (q ^ 2) * (∑' m : ℕ, Sterm q m)) := by
        rw [heine_bridge q hq hq0]
      _ = _ := by
        rw [slater25 q hq hq0, J6_product q hq]
        field_simp [hE] <;> ring

end

end RNotes.PartI.Chapter11.Entry_11_3_5_Proof


