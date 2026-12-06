-- Prove2me | Definitions.hex_24.hex_11.Def_RNotes_PartI_Chapter11_Entry_11_4_1_RogersSelberg
-- name    : RNotes_PartI_Chapter11_Entry_11_4_1_RogersSelberg
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:05:24.567855+00:00
-- url     : https://prove2.me/theorems/2411a547-f0da-54fe-85c2-f58e22499808
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_4_1_RogersSelberg
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_4_1_RogersSelberg` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 76 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_4_1_RogersSelberg of the rnote repository at 70aab5fc.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Definitions.hex_6e.hex_03.Def_RNotesQseries_Chapter07_RRStep1
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The middle Rogers--Selberg identity, using a finite Gaussian recurrence
and the removable-parameter q-Gauss theorem. The integer-index Gaussian
support/Pascal lemmas below are taken from the pinned Entry_3_5_5 proof. -/

namespace RNotes.PartI.Chapter11.Entry_11_4_1_RogersSelberg

open RNotes Filter
open scoped BigOperators Topology

noncomputable section

private def gaussianZ (q : ℂ) (N : ℕ) (k : ℤ) : ℂ :=
  RNotesQseries.PartII.Ch07.gBz q N k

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


private theorem gz_neg (q : ℂ) (N : ℕ) (k : ℤ) (hk : k < 0) :
    gaussianZ q N k = 0 :=
  RNotesQseries.PartII.Ch07.gBz_neg q N k hk

private theorem gz_gt (q : ℂ) (N : ℕ) (k : ℤ) (hk : (N : ℤ) < k) :
    gaussianZ q N k = 0 :=
  RNotesQseries.PartII.Ch07.gBz_gt q N k hk

private def tr (k : ℤ) : ℤ := k * (k - 1) / 2

private theorem tr_spec (k : ℤ) : 2 * tr k = k * (k - 1) := by
  exact Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd

private theorem tr_succ (k : ℤ) : tr (k + 1) = tr k + k := by
  have h1 := tr_spec (k + 1)
  have h2 := tr_spec k
  nlinarith only [h1, h2]

private theorem tr_neg (k : ℤ) : tr (-k) = tr k + k := by
  have h1 := tr_spec (-k)
  have h2 := tr_spec k
  nlinarith only [h1, h2]

private theorem tr_forward (k : ℤ) : k * (k + 1) / 2 = tr k + k := by
  have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_succ_self k).two_dvd
  nlinarith only [h1, tr_spec k]

private def w (q : ℂ) (h k : ℤ) : ℂ :=
  (-1 : ℂ) ^ k * q ^ (3 * tr k + h * k)

private theorem w_succ (q : ℂ) (hq0 : q ≠ 0) (h k : ℤ) :
    w q h (k + 1) = -(q ^ h) * w q (h + 3) k := by
  have hs : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    ring
  unfold w
  rw [hs, tr_succ,
    show 3 * (tr k + k) + h * (k + 1) =
      (3 * tr k + (h + 3) * k) + h by ring, zpow_add₀ hq0]
  ring

private theorem w_neg (q : ℂ) (h k : ℤ) :
    w q h (-k) = w q (3 - h) k := by
  have hs : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
    rw [show -k = (-1 : ℤ) * k by ring, zpow_mul]
    norm_num
  unfold w
  rw [hs, tr_neg]
  congr 2 <;> ring

private theorem w_move (q : ℂ) (hq0 : q ≠ 0) (h k e f g : ℤ)
    (he : h * k + e = g * k + f) :
    w q h k * q ^ e = q ^ f * w q g k := by
  unfold w
  calc
    _ = (-1 : ℂ) ^ k * q ^ (3 * tr k + h * k + e) := by
      rw [zpow_add₀ hq0 (3 * tr k + h * k) e] <;> ring
    _ = (-1 : ℂ) ^ k * q ^ (3 * tr k + g * k + f) := by
      rw [show 3 * tr k + h * k + e = 3 * tr k + g * k + f by
        linarith only [he]]
    _ = _ := by
      rw [zpow_add₀ hq0 (3 * tr k + g * k) f] <;> ring

private theorem pow_two_zpow (q : ℂ) (m : ℤ) :
    (q ^ (2 : ℕ)) ^ m = q ^ (2 * m) := by
  calc
    (q ^ (2 : ℕ)) ^ m = (q ^ (2 : ℤ)) ^ m :=
      congrArg (fun x : ℂ => x ^ m) (zpow_natCast q 2).symm
    _ = _ := (zpow_mul q (2 : ℤ) m).symm

private theorem pow_two_toNat (q : ℂ) (m : ℤ) (hm : 0 ≤ m) :
    (q ^ (2 : ℕ)) ^ m.toNat = q ^ (2 * m) := by
  rw [← zpow_natCast (q ^ (2 : ℕ)) m.toNat,
    Int.toNat_of_nonneg hm, pow_two_zpow]

private def ft (q : ℂ) (h : ℤ) (N : ℕ) (r k : ℤ) : ℂ :=
  w q h k * gaussianZ (q ^ 2) N (r - k)

private def F (q : ℂ) (h : ℤ) (N : ℕ) (r : ℤ) : ℂ :=
  ∑' k : ℤ, ft q h N r k

private theorem ft_summable (q : ℂ) (h : ℤ) (N : ℕ) (r : ℤ) :
    Summable (ft q h N r) := by
  apply summable_of_ne_finset_zero
    (s := Finset.Icc (r - (N : ℤ)) r)
  intro k hk
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  unfold ft
  by_cases hl : r - (N : ℤ) ≤ k
  · rw [gz_neg _ _ _ (by omega : r - k < 0), mul_zero]
  · rw [gz_gt _ _ _ (by omega : (N : ℤ) < r - k), mul_zero]

private theorem ft_upper (q : ℂ) (hq0 : q ≠ 0) (h : ℤ) (N : ℕ) (r k : ℤ) :
    ft q h (N + 1) r k =
      q ^ (2 * r) * ft q (h - 2) N r k + ft q h N (r - 1) k := by
  unfold ft
  rw [gaussianZ_upper (q ^ 2) N (r - k),
    show r - k - 1 = r - 1 - k by ring]
  by_cases hk : 0 ≤ r - k
  · have hw : w q h k * (q ^ 2) ^ (r - k).toNat =
        q ^ (2 * r) * w q (h - 2) k := by
      rw [pow_two_toNat q (r - k) hk]
      exact w_move q hq0 h k (2 * (r - k)) (2 * r) (h - 2) (by ring)
    rw [mul_add, ← mul_assoc, hw]
    ring
  · rw [gz_neg (q ^ 2) N (r - k) (by omega)]
    ring

private theorem ft_lower (q : ℂ) (hq0 : q ≠ 0) (h : ℤ) (N : ℕ) (r k : ℤ) :
    ft q h (N + 1) r k =
      ft q h N r k + q ^ (2 * ((N : ℤ) + 1 - r)) * ft q (h + 2) N (r - 1) k := by
  unfold ft
  rw [gaussianZ_lower (q ^ 2) N (r - k),
    show r - k - 1 = r - 1 - k by ring]
  by_cases hk : 0 ≤ (N : ℤ) + 1 - (r - k)
  · have hw : w q h k * (q ^ 2) ^ ((N : ℤ) + 1 - (r - k)).toNat =
        q ^ (2 * ((N : ℤ) + 1 - r)) * w q (h + 2) k := by
      rw [pow_two_toNat q _ hk]
      exact w_move q hq0 h k (2 * ((N : ℤ) + 1 - (r - k)))
        (2 * ((N : ℤ) + 1 - r)) (h + 2) (by ring)
    rw [mul_add, ← mul_assoc, hw]
    ring
  · rw [gz_gt (q ^ 2) N (r - 1 - k) (by omega)]
    ring

private theorem F_upper (q : ℂ) (hq0 : q ≠ 0) (h : ℤ) (N : ℕ) (r : ℤ) :
    F q h (N + 1) r =
      q ^ (2 * r) * F q (h - 2) N r + F q h N (r - 1) := by
  calc
    _ = ∑' k : ℤ, (q ^ (2 * r) * ft q (h - 2) N r k + ft q h N (r - 1) k) :=
      tsum_congr (ft_upper q hq0 h N r)
    _ = _ := by
      rw [((ft_summable q (h - 2) N r).mul_left _).tsum_add
        (ft_summable q h N (r - 1)), tsum_mul_left] <;> rfl

private theorem F_lower (q : ℂ) (hq0 : q ≠ 0) (h : ℤ) (N : ℕ) (r : ℤ) :
    F q h (N + 1) r =
      F q h N r + q ^ (2 * ((N : ℤ) + 1 - r)) * F q (h + 2) N (r - 1) := by
  calc
    _ = ∑' k : ℤ, (ft q h N r k +
        q ^ (2 * ((N : ℤ) + 1 - r)) * ft q (h + 2) N (r - 1) k) :=
      tsum_congr (ft_lower q hq0 h N r)
    _ = _ := by
      rw [(ft_summable q h N r).tsum_add
        ((ft_summable q (h + 2) N (r - 1)).mul_left _), tsum_mul_left] <;> rfl

private theorem F_shift (q : ℂ) (hq0 : q ≠ 0) (h : ℤ) (N : ℕ) (r : ℤ) :
    F q h N r = -(q ^ h) * F q (h + 3) N (r - 1) := by
  calc
    _ = ∑' k : ℤ, ft q h N r (k + 1) := by
      simpa [F] using ((Equiv.addRight (1 : ℤ)).tsum_eq (ft q h N r)).symm
    _ = ∑' k : ℤ, -(q ^ h) * ft q (h + 3) N (r - 1) k := by
      apply tsum_congr
      intro k
      unfold ft
      rw [w_succ q hq0, show r - (k + 1) = r - 1 - k by ring]
      ring
    _ = _ := by rw [tsum_mul_left]; rfl

private theorem F_reflect (q : ℂ) (h : ℤ) (N : ℕ) (r : ℤ) :
    F q h N r = F q (3 - h) N ((N : ℤ) - r) := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun k => -k
      invFun := fun k => -k
      left_inv := fun k => neg_neg k
      right_inv := fun k => neg_neg k }
  calc
    _ = ∑' k : ℤ, ft q h N r (-k) := by
      exact (e.tsum_eq (ft q h N r)).symm
    _ = _ := by
      unfold F
      apply tsum_congr
      intro k
      unfold ft
      rw [w_neg, gaussianZ_symm (q ^ 2) N (r - -k),
        show (N : ℤ) - (r - -k) = (N : ℤ) - r - k by ring]

private theorem F_anti (q : ℂ) (hq0 : q ≠ 0) (N : ℕ) (r : ℤ) :
    F q 3 N r = -F q 3 N ((N : ℤ) - r - 1) := by
  calc
    _ = F q 0 N ((N : ℤ) - r) := by
      simpa only [sub_self] using F_reflect q 3 N r
    _ = _ := by
      rw [F_shift q hq0 0 N ((N : ℤ) - r)]
      norm_num

private theorem F_zero (q : ℂ) (h : ℤ) : F q h 0 0 = 1 := by
  unfold F
  rw [tsum_eq_single (0 : ℤ)]
  · simp [ft, w, tr, gaussianZ_zero_right]
  · intro k hk
    unfold ft
    rcases lt_or_gt_of_ne hk with hk | hk
    · rw [gz_gt (q ^ 2) 0 (0 - k) (by omega), mul_zero]
    · rw [gz_neg (q ^ 2) 0 (0 - k) (by omega), mul_zero]

/- The simultaneous recurrence for the central Gaussian sums. -/
set_option maxHeartbeats 1000000 in
private theorem central (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    F q 1 (2 * n) (n : ℤ) = Upstream.finiteQPoch q (q ^ 2) n ∧
    F q 3 (2 * n) (n : ℤ) =
      q ^ (2 * (n : ℤ)) * Upstream.finiteQPoch q (q ^ 2) n := by
  induction n with
  | zero =>
    constructor <;> simp only [Nat.mul_zero, Nat.cast_zero, mul_zero,
      zpow_zero, one_mul, Upstream.finiteQPoch_zero, F_zero]
  | succ n ih =>
    let a : ℂ := Upstream.finiteQPoch q (q ^ 2) n
    let p : ℂ := q ^ (2 * (n : ℤ) + 1)
    have ha : F q 1 (2 * n) (n : ℤ) = a := ih.1
    have h3 : F q 3 (2 * n) (n : ℤ) = q ^ (2 * (n : ℤ)) * a := ih.2
    have hp2 : q ^ (2 * (n : ℤ) + 2) = p * q := by
      dsimp [p]
      rw [show 2 * (n : ℤ) + 2 = (2 * (n : ℤ) + 1) + 1 by ring,
        zpow_add₀ hq0, zpow_one]
    have hpp : q ^ (2 * (n : ℤ) + 2) * q ^ (2 * (n : ℤ)) = p ^ 2 := by
      dsimp [p]
      rw [pow_two, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      ring
    have ha2 : F q 2 (2 * n) (n : ℤ) = a := by
      have H := F_reflect q 2 (2 * n) (n : ℤ)
      rw [show ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) by push_cast; ring] at H
      change F q 2 (2 * n) (n : ℤ) = F q 1 (2 * n) (n : ℤ) at H
      exact H.trans ha
    have h4 : q * F q 4 (2 * n) ((n : ℤ) - 1) = -a := by
      have H := F_shift q hq0 1 (2 * n) (n : ℤ)
      change F q 1 (2 * n) (n : ℤ) =
        -(q ^ (1 : ℤ)) * F q 4 (2 * n) ((n : ℤ) - 1) at H
      rw [ha, zpow_one] at H
      linear_combination H
    have hB : F q 2 (2 * n + 1) (n : ℤ) = (1 - p) * a := by
      have H := F_lower q hq0 2 (2 * n) (n : ℤ)
      rw [show 2 * (((2 * n : ℕ) : ℤ) + 1 - (n : ℤ)) =
        2 * (n : ℤ) + 2 by push_cast; ring] at H
      change F q 2 (2 * n + 1) (n : ℤ) =
        F q 2 (2 * n) (n : ℤ) +
          q ^ (2 * (n : ℤ) + 2) * F q 4 (2 * n) ((n : ℤ) - 1) at H
      rw [ha2, hp2, mul_assoc, h4] at H
      calc
        _ = a + p * -a := H
        _ = _ := by ring
    have h3neg : F q 3 (2 * n) ((n : ℤ) - 1) =
        -(q ^ (2 * (n : ℤ)) * a) := by
      rw [F_anti q hq0 (2 * n) ((n : ℤ) - 1),
        show ((2 * n : ℕ) : ℤ) - ((n : ℤ) - 1) - 1 =
          (n : ℤ) by push_cast; ring, h3]
    have hC : F q 1 (2 * n + 1) (n : ℤ) = (1 - p ^ 2) * a := by
      have H := F_lower q hq0 1 (2 * n) (n : ℤ)
      rw [show 2 * (((2 * n : ℕ) : ℤ) + 1 - (n : ℤ)) =
        2 * (n : ℤ) + 2 by push_cast; ring] at H
      change F q 1 (2 * n + 1) (n : ℤ) =
        F q 1 (2 * n) (n : ℤ) +
          q ^ (2 * (n : ℤ) + 2) * F q 3 (2 * n) ((n : ℤ) - 1) at H
      rw [ha, h3neg] at H
      calc
        _ = a + q ^ (2 * (n : ℤ) + 2) * -(q ^ (2 * (n : ℤ)) * a) := H
        _ = a - (q ^ (2 * (n : ℤ) + 2) * q ^ (2 * (n : ℤ))) * a := by ring
        _ = _ := by rw [hpp]; ring
    have hm : q * F q (-1) (2 * n + 1) ((n : ℤ) + 1) =
        -F q 2 (2 * n + 1) (n : ℤ) := by
      rw [F_shift q hq0 (-1) (2 * n + 1) ((n : ℤ) + 1)]
      change q * (-(q ^ (-1 : ℤ)) * F q 2 (2 * n + 1) ((n : ℤ) + 1 - 1)) = _
      rw [add_sub_cancel_right, zpow_neg_one]
      field_simp [hq0] <;> ring
    have hAnew : F q 1 (2 * (n + 1)) ((n : ℤ) + 1) = (1 - p) * a := by
      have H := F_upper q hq0 1 (2 * n + 1) ((n : ℤ) + 1)
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
        show 2 * ((n : ℤ) + 1) = 2 * (n : ℤ) + 2 by ring,
        add_sub_cancel_right] at H
      change F q 1 (2 * (n + 1)) ((n : ℤ) + 1) =
        q ^ (2 * (n : ℤ) + 2) * F q (-1) (2 * n + 1) ((n : ℤ) + 1) +
          F q 1 (2 * n + 1) (n : ℤ) at H
      rw [hp2, mul_assoc, hm, hB, hC] at H
      calc
        _ = p * -((1 - p) * a) + (1 - p ^ 2) * a := H
        _ = _ := by ring
    have hodd : F q 3 (2 * n + 1) (n : ℤ) = 0 := by
      have H := F_anti q hq0 (2 * n + 1) (n : ℤ)
      rw [show ((2 * n + 1 : ℕ) : ℤ) - (n : ℤ) - 1 =
        (n : ℤ) by push_cast; ring] at H
      linear_combination (1 / 2 : ℂ) * H
    have href : F q 1 (2 * n + 1) ((n : ℤ) + 1) =
        F q 2 (2 * n + 1) (n : ℤ) := by
      have H := F_reflect q 1 (2 * n + 1) ((n : ℤ) + 1)
      rw [show ((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) + 1) =
        (n : ℤ) by push_cast; ring] at H
      exact H
    have h3new : F q 3 (2 * (n + 1)) ((n : ℤ) + 1) =
        q ^ (2 * ((n : ℤ) + 1)) * ((1 - p) * a) := by
      have H := F_upper q hq0 3 (2 * n + 1) ((n : ℤ) + 1)
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
        add_sub_cancel_right] at H
      change F q 3 (2 * (n + 1)) ((n : ℤ) + 1) =
        q ^ (2 * ((n : ℤ) + 1)) * F q 1 (2 * n + 1) ((n : ℤ) + 1) +
          F q 3 (2 * n + 1) (n : ℤ) at H
      rw [href, hB, hodd, add_zero] at H
      exact H
    have hp : p = q * (q ^ 2) ^ n := by
      dsimp [p]
      rw [show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, pow_succ', pow_mul]
    have haSucc : Upstream.finiteQPoch q (q ^ 2) (n + 1) = (1 - p) * a := by
      rw [Upstream.finiteQPoch_succ, hp]
      dsimp [a]
      ring
    constructor
    · simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, haSucc] using hAnew
    · simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, haSucc] using h3new

private theorem central_two (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    F q 2 (2 * n) (n : ℤ) = Upstream.finiteQPoch q (q ^ 2) n := by
  have H := F_reflect q 2 (2 * n) (n : ℤ)
  rw [show ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) by push_cast; ring] at H
  change F q 2 (2 * n) (n : ℤ) = F q 1 (2 * n) (n : ℤ) at H
  exact H.trans (central q hq0 n).1

/-! The bilateral Bailey kernel. -/

private theorem norm_pow_disk (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) (hm : m ≠ 0) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hm

private theorem poch_bridge (a q : ℂ) (n : ℕ) :
    poch a q n = Upstream.finiteQPoch a q n :=
  (finiteQPoch_eq_prod_range a q n).symm

private theorem finite_signpair (q Q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (Q ^ 2) n =
      Upstream.finiteQPoch q Q n * Upstream.finiteQPoch (-q) Q n := by
  rw [finiteQPoch_eq_prod_range (q ^ 2) (Q ^ 2) n,
    finiteQPoch_eq_prod_range q Q n,
    finiteQPoch_eq_prod_range (-q) Q n, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [show (Q ^ 2) ^ j = (Q ^ j) ^ 2 by
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega]
  ring

private theorem finite_split (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) =
      Upstream.finiteQPoch q (q ^ 2) n *
        (Upstream.finiteQPoch (-q) (q ^ 2) n *
          Upstream.finiteQPoch (q ^ 4) (q ^ 4) n) := by
  have h := finiteQPoch_even_odd (q ^ 2) (q ^ 2) n
  rw [show q ^ 2 * q ^ 2 = (q ^ 2) ^ 2 by ring, finite_signpair q (q ^ 2) n,
    show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
  calc
    _ = _ := h
    _ = _ := by ring

private def K (q : ℂ) (n : ℕ) (k : ℤ) : ℂ :=
  if k.natAbs ≤ n then
    w q 2 k * (q ^ 2) ^ (n ^ 2) /
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k.natAbs) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n + k.natAbs))
  else 0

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

private theorem K_mul_euler (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (k : ℤ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) * K q n k =
      (q ^ 2) ^ (n ^ 2) * ft q 2 (2 * n) (n : ℤ) k := by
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
    rw [K, if_pos hk, ft, central_gaussian _ _ _ hk, ← hprod]
    field_simp [hL, hR] <;> ring
  · rw [K, if_neg hk, ft, central_gaussian_zero _ _ _ hk]
    ring

private theorem K_row (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (∑' k : ℤ, K q n k) =
      q ^ (2 * n ^ 2) / (poch (-q) (q ^ 2) n * poch (q ^ 4) (q ^ 4) n) := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have h4 := norm_pow_disk q hq 4 (by norm_num)
  have hE := finiteEulerPochhammer_ne_zero (q ^ 2) hQ (2 * n)
  have hL := finiteQPoch_ne_zero_of_norm_lt_one (-q) (q ^ 2)
    (by simpa only [norm_neg] using hq) hQ n
  have hR := finiteEulerPochhammer_ne_zero (q ^ 4) h4 n
  apply mul_left_cancel₀ hE
  calc
    _ = ∑' k : ℤ, Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) * K q n k := by
      rw [tsum_mul_left]
    _ = ∑' k : ℤ, (q ^ 2) ^ (n ^ 2) * ft q 2 (2 * n) (n : ℤ) k :=
      tsum_congr (K_mul_euler q hq n)
    _ = (q ^ 2) ^ (n ^ 2) * F q 2 (2 * n) (n : ℤ) := by
      rw [tsum_mul_left]
      rfl
    _ = _ := by
      rw [central_two q hq0 n, finite_split q n,
        poch_bridge (-q) (q ^ 2) n, poch_bridge (q ^ 4) (q ^ 4) n, ← pow_mul]
      field_simp [hL, hR] <;> ring

private theorem norm_w_le_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℤ) :
    ‖w q 2 k‖ ≤ 1 := by
  have hprod : 0 ≤ k * (3 * k + 1) := by
    by_cases hk : 0 ≤ k
    · exact mul_nonneg hk (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have he : 0 ≤ 3 * tr k + 2 * k := by
    nlinarith only [tr_spec k, hprod]
  have he' : 3 * tr k + 2 * k = (((3 * tr k + 2 * k).toNat : ℕ) : ℤ) :=
    (Int.toNat_of_nonneg he).symm
  unfold w
  rw [he', zpow_natCast, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_pow]
  exact pow_le_one₀ (norm_nonneg q) hq.le

private theorem norm_geo_int (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℤ => ‖q‖ ^ k.natAbs) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  apply Summable.of_nat_of_neg_add_one
  · simpa using hg
  · have H := hg.mul_right ‖q‖
    convert H using 1 <;> (try rfl)

set_option maxHeartbeats 1000000 in
private theorem K_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℤ => K q p.1 p.2) := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (q ^ 2) (q ^ 2) hQ (eulerPochhammerInfinity_ne_zero (q ^ 2) hQ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hm : Summable (fun p : ℕ × ℤ =>
      (C * C) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2.natAbs)) :=
    (hg.mul_of_nonneg (norm_geo_int q hq) (fun _ => by positivity)
      (fun _ => by positivity)).mul_left _
  apply hm.of_norm_bounded
  rintro ⟨n,k⟩
  by_cases hk : k.natAbs ≤ n
  · have hnn : n ≤ n ^ 2 := by
      cases n with
      | zero => norm_num
      | succ n => nlinarith [Nat.zero_le n]
    have hp : ‖(q ^ 2) ^ (n ^ 2)‖ ≤ ‖q‖ ^ n * ‖q‖ ^ k.natAbs := by
      rw [norm_pow, norm_pow, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    rw [K, if_pos hk, div_eq_mul_inv, mul_inv_rev]
    simp only [norm_mul]
    calc
      _ ≤ 1 * (‖q‖ ^ n * ‖q‖ ^ k.natAbs) * (C * C) := by
        gcongr <;> first
          | exact norm_w_le_one q hq k
          | exact hp
          | exact hC (n + k.natAbs)
          | exact hC (n - k.natAbs)
          | positivity
      _ = _ := by ring
  · rw [K, if_neg hk, norm_zero]
    positivity

/-! Durfee rectangle evaluation from the existing polynomial continuation
of the limiting q-Gauss theorem (Entry 1.3.2). -/

open RNotes.PartII.Chapter01.Entry_1_3_2 (scaledFinitePoch scaledFinitePoch_succ)

private theorem scaled_zero_weight (b Q : ℂ) (n : ℕ) :
    scaledFinitePoch 0 b Q n * Q ^ RNotesQseries.triangular n =
      b ^ n * Q ^ (n ^ 2) := by
  induction n with
  | zero => simp [scaledFinitePoch]
  | succ n ih =>
    rw [scaledFinitePoch_succ,
      show RNotesQseries.triangular (n + 1) =
        RNotesQseries.triangular n + (n + 1) from
          RNotesQseries.triangular_succ n,
      pow_add Q (RNotesQseries.triangular n) (n + 1), zero_add]
    calc
      _ = (scaledFinitePoch 0 b Q n * Q ^ RNotesQseries.triangular n) *
          b * Q ^ n * Q ^ (n + 1) := by ring
      _ = _ := by
        rw [ih, pow_succ b, show (n + 1) ^ 2 = n ^ 2 + n + (n + 1) by ring,
          pow_add Q (n ^ 2 + n) (n + 1), pow_add Q (n ^ 2) n]
        ring

private theorem durfee (b Q : ℂ) (hQ : ‖Q‖ < 1)
    (hb : ∀ n : ℕ, Upstream.finiteQPoch (b * Q) Q n ≠ 0) :
    (∑' n : ℕ, b ^ n * Q ^ (n ^ 2) /
      (Upstream.finiteQPoch Q Q n * Upstream.finiteQPoch (b * Q) Q n)) =
      (qPochhammerInfinity (b * Q) Q)⁻¹ := by
  have H := RNotes.PartII.Chapter01.Entry_1_3_2.removableExtension 0 b Q hQ hb
  unfold RNotes.PartII.Chapter01.Entry_1_3_2.crossMultipliedStatement at H
  simp only [neg_zero, zero_mul] at H
  have hz : qPochhammerInfinity 0 Q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hz] at H
  have hs : RNotes.PartII.Chapter01.Entry_1_3_2.series 0 b Q =
      ∑' n : ℕ, b ^ n * Q ^ (n ^ 2) /
        (Upstream.finiteQPoch Q Q n * Upstream.finiteQPoch (b * Q) Q n) := by
    unfold RNotes.PartII.Chapter01.Entry_1_3_2.series
    apply tsum_congr
    intro n
    unfold RNotes.PartII.Chapter01.Entry_1_3_2.extendedTerm
    rw [scaled_zero_weight]
  rw [hs] at H
  have hn := qPochhammerInfinity_ne_zero_of_finiteQPoch (b * Q) Q hQ hb
  rw [← one_div]
  apply (eq_div_iff hn).mpr
  rw [mul_comm]
  exact H.symm

private theorem K_shift (q : ℂ) (k : ℤ) (s : ℕ) :
    K q (s + k.natAbs) k =
      (w q 2 k * (q ^ 2) ^ (k.natAbs ^ 2) /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * k.natAbs)) *
      (((q ^ 2) ^ (2 * k.natAbs)) ^ s * (q ^ 2) ^ (s ^ 2) /
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) s *
          Upstream.finiteQPoch ((q ^ 2) ^ (2 * k.natAbs) * (q ^ 2)) (q ^ 2) s)) := by
  let m := k.natAbs
  change K q (s + m) k = _
  unfold K
  rw [if_pos (show k.natAbs ≤ s + m by dsimp [m]; omega),
    show s + m - k.natAbs = s by dsimp [m]; omega,
    show s + m + k.natAbs = 2 * m + s by dsimp [m]; omega,
    finiteQPoch_add (q ^ 2) (q ^ 2) (2 * m) s,
    show q ^ 2 * (q ^ 2) ^ (2 * m) = (q ^ 2) ^ (2 * m) * q ^ 2 by ring]
  have hp : (q ^ 2) ^ ((s + m) ^ 2) =
      (q ^ 2) ^ (m ^ 2) * ((q ^ 2) ^ (2 * m)) ^ s * (q ^ 2) ^ (s ^ 2) := by
    rw [show (s + m) ^ 2 = m ^ 2 + (2 * m) * s + s ^ 2 by ring,
      pow_add (q ^ 2) (m ^ 2 + (2 * m) * s) (s ^ 2),
      pow_add (q ^ 2) (m ^ 2) ((2 * m) * s),
      pow_mul (q ^ 2) (2 * m) s]
  rw [hp]
  simp only [div_eq_mul_inv, mul_inv_rev, m] <;> ring

set_option maxHeartbeats 1000000 in
private theorem K_column (q : ℂ) (hq : ‖q‖ < 1) (k : ℤ)
    (hs : Summable (fun n : ℕ => K q n k)) :
    (∑' n : ℕ, K q n k) =
      w q 2 k * (q ^ 2) ^ (k.natAbs ^ 2) /
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  let m := k.natAbs
  let Q := q ^ 2
  let b := Q ^ (2 * m)
  have hQ : ‖Q‖ < 1 := norm_pow_disk q hq 2 (by norm_num)
  have hbQ : ‖b * Q‖ < 1 := by
    dsimp [b]
    rw [← pow_succ, norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have hb (n : ℕ) : Upstream.finiteQPoch (b * Q) Q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (b * Q) Q hbQ hQ n
  have hzero : (∑ i ∈ Finset.range m, K q i k) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [K, if_neg (show ¬ k.natAbs ≤ i by
      have hh := Finset.mem_range.mp hi
      dsimp [m] at hh
      omega)]
  have htail := hs.sum_add_tsum_nat_add m
  rw [hzero, zero_add] at htail
  have hsplit : qPochhammerInfinity Q Q =
      Upstream.finiteQPoch Q Q (2 * m) * qPochhammerInfinity (b * Q) Q := by
    have H := qPochhammerInfinity_eq_finite_mul_shift Q Q hQ (2 * m)
    change qPochhammerInfinity Q Q =
      Upstream.finiteQPoch Q Q (2 * m) * qPochhammerInfinity (Q * b) Q at H
    rwa [mul_comm Q b] at H
  calc
    _ = ∑' s : ℕ, K q (s + m) k := htail.symm
    _ = ∑' s : ℕ, (w q 2 k * Q ^ (m ^ 2) / Upstream.finiteQPoch Q Q (2 * m)) *
          (b ^ s * Q ^ (s ^ 2) /
            (Upstream.finiteQPoch Q Q s * Upstream.finiteQPoch (b * Q) Q s)) :=
      tsum_congr (K_shift q k)
    _ = (w q 2 k * Q ^ (m ^ 2) / Upstream.finiteQPoch Q Q (2 * m)) *
        (qPochhammerInfinity (b * Q) Q)⁻¹ := by
      rw [tsum_mul_left, durfee b Q hQ hb]
    _ = _ := by
      change _ = w q 2 k * Q ^ (m ^ 2) / qPochhammerInfinity Q Q
      rw [hsplit]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem theta_bridge (a b : ℂ) : theta a b = ramanujanTheta a b := by
  unfold theta ramanujanTheta
  apply tsum_congr
  intro k
  unfold ramanujanThetaTerm
  have hf := thetaForwardExponent_cast k
  have hb := thetaBackwardExponent_cast k
  unfold thetaForwardInteger at hf
  unfold thetaBackwardInteger at hb
  rw [← hf, ← hb, zpow_natCast, zpow_natCast]

private theorem w_theta (q : ℂ) (hq0 : q ≠ 0) (k : ℤ) :
    w q 2 k * (q ^ 2) ^ (k.natAbs ^ 2) =
      (-(q ^ 4)) ^ (k * (k + 1) / 2) * (-(q ^ 3)) ^ (k * (k - 1) / 2) := by
  have habs : ((k.natAbs ^ 2 : ℕ) : ℤ) = k ^ 2 := by
    push_cast
    rw [sq_abs]
  have hs : (-1 : ℂ) ^ (tr k + k) * (-1 : ℂ) ^ tr k = (-1 : ℂ) ^ k := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show tr k + k + tr k = 2 * tr k + k by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
    norm_num
  have hexp : 3 * tr k + 2 * k + 2 * k ^ 2 = 4 * (tr k + k) + 3 * tr k := by
    nlinarith only [tr_spec k]
  rw [tr_forward k]
  change w q 2 k * (q ^ 2) ^ (k.natAbs ^ 2) =
    (-(q ^ 4)) ^ (tr k + k) * (-(q ^ 3)) ^ tr k
  unfold w
  rw [← zpow_natCast (q ^ 2) (k.natAbs ^ 2), pow_two_zpow, habs,
    mul_assoc, ← zpow_add₀ hq0, hexp]
  calc
    _ = ((-1 : ℂ) ^ (tr k + k) * (-1 : ℂ) ^ tr k) *
        (q ^ (4 * (tr k + k)) * q ^ (3 * tr k)) := by
      rw [hs, ← zpow_add₀ hq0]
    _ = _ := by
      have h4 : q ^ (4 : ℤ) = q ^ (4 : ℕ) := zpow_natCast q 4
      have h3 : q ^ (3 : ℤ) = q ^ (3 : ℕ) := zpow_natCast q 3
      rw [show -(q ^ 4) = (-1 : ℂ) * q ^ (4 : ℤ) by rw [h4, neg_one_mul],
        show -(q ^ 3) = (-1 : ℂ) * q ^ (3 : ℤ) by rw [h3, neg_one_mul],
        mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
      ring

set_option maxHeartbeats 1000000 in
/-- Middle Rogers--Selberg identity in exactly the chapter's notation. -/
theorem middle (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n ^ 2) /
      (poch (-q) (q ^ 2) n * poch (q ^ 4) (q ^ 4) n)) =
      theta (-(q ^ 4)) (-(q ^ 3)) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    have hleft : (∑' n : ℕ, (0 : ℂ) ^ (2 * n ^ 2) /
        (poch (-(0 : ℂ)) ((0 : ℂ) ^ 2) n *
          poch ((0 : ℂ) ^ 4) ((0 : ℂ) ^ 4) n)) = 1 := by
      rw [tsum_eq_single 0]
      · simp [poch]
      · intro n hn
        have hn' : 0 < n := Nat.pos_of_ne_zero hn
        have hp : 2 * n ^ 2 ≠ 0 := by positivity
        simp [hp]
    rw [hleft, theta_bridge]
    simp [ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor]
  · have hs := K_summable q hq
    calc
      _ = ∑' n : ℕ, ∑' k : ℤ, K q n k :=
        tsum_congr fun n => (K_row q hq hq0 n).symm
      _ = ∑' k : ℤ, ∑' n : ℕ, K q n k := hs.tsum_comm.symm
      _ = ∑' k : ℤ, w q 2 k * (q ^ 2) ^ (k.natAbs ^ 2) /
          qPochhammerInfinity (q ^ 2) (q ^ 2) :=
        tsum_congr fun k => K_column q hq k (hs.prod_symm.prod_factor k)
      _ = _ := by
        simp only [div_eq_mul_inv, tsum_mul_right]
        apply congrArg (fun z : ℂ => z * (qPochhammerInfinity (q ^ 2) (q ^ 2))⁻¹)
        unfold theta
        exact tsum_congr (w_theta q hq0)


/-! The odd Gaussian rows for the two outer Rogers--Selberg identities.
Unlike the middle identity, the support interval is [-n-1,n]. -/

private def oddIndex (k : ℤ) : ℕ :=
  if 0 ≤ k then k.toNat else (-k - 1).toNat

private theorem oddIndex_pos (k : ℤ) (hk : 0 ≤ k) :
    (oddIndex k : ℤ) = k := by
  rw [oddIndex, if_pos hk, Int.toNat_of_nonneg hk]

private theorem oddIndex_neg (k : ℤ) (hk : k < 0) :
    (oddIndex k : ℤ) = -k - 1 := by
  rw [oddIndex, if_neg (not_le.mpr hk), Int.toNat_of_nonneg (by omega)]

private theorem oddIndex_weight (k : ℤ) :
    ((oddIndex k * (oddIndex k + 1) : ℕ) : ℤ) = k * (k + 1) := by
  push_cast
  by_cases hk : 0 ≤ k
  · rw [oddIndex_pos k hk]
  · rw [oddIndex_neg k (by omega)]
    ring

private theorem odd_geo (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℤ => ‖q‖ ^ oddIndex k) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  apply Summable.of_nat_of_neg_add_one
  · refine hg.congr (fun n => ?_)
    have he : oddIndex (n : ℤ) = n := by
      exact_mod_cast oddIndex_pos (n : ℤ) (by omega)
    rw [he]
  · refine hg.congr (fun n => ?_)
    have he : oddIndex (-((n : ℤ) + 1)) = n := by
      have hh := oddIndex_neg (-((n : ℤ) + 1)) (by omega)
      omega
    rw [he]

private def oddP (q : ℂ) (n : ℕ) : ℂ :=
  q * (q ^ 2) ^ n

private theorem oddP_zpow (q : ℂ) (n : ℕ) :
    oddP q n = q ^ (2 * (n : ℤ) + 1) := by
  unfold oddP
  rw [show 2 * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, ← pow_mul, pow_succ]
  ring

private theorem oddF_one (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    F q 1 (2 * n + 1) (n : ℤ) =
      (1 - oddP q n ^ 2) * Upstream.finiteQPoch q (q ^ 2) n := by
  let A := Upstream.finiteQPoch q (q ^ 2) n
  have ha : F q 1 (2 * n) (n : ℤ) = A := (central q hq0 n).1
  have h3 : F q 3 (2 * n) (n : ℤ) = q ^ (2 * (n : ℤ)) * A :=
    (central q hq0 n).2
  have h3neg : F q 3 (2 * n) ((n : ℤ) - 1) =
      -(q ^ (2 * (n : ℤ)) * A) := by
    rw [F_anti q hq0 (2 * n) ((n : ℤ) - 1),
      show ((2 * n : ℕ) : ℤ) - ((n : ℤ) - 1) - 1 =
        (n : ℤ) by push_cast; ring, h3]
  have hpp : q ^ (2 * (n : ℤ) + 2) * q ^ (2 * (n : ℤ)) =
      oddP q n ^ 2 := by
    rw [oddP_zpow, pow_two, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    ring
  have H := F_lower q hq0 1 (2 * n) (n : ℤ)
  rw [show 2 * (((2 * n : ℕ) : ℤ) + 1 - (n : ℤ)) =
      2 * (n : ℤ) + 2 by push_cast; ring] at H
  change F q 1 (2 * n + 1) (n : ℤ) =
    F q 1 (2 * n) (n : ℤ) +
      q ^ (2 * (n : ℤ) + 2) * F q 3 (2 * n) ((n : ℤ) - 1) at H
  rw [ha, h3neg] at H
  change F q 1 (2 * n + 1) (n : ℤ) = (1 - oddP q n ^ 2) * A
  calc
    _ = A + q ^ (2 * (n : ℤ) + 2) * -(q ^ (2 * (n : ℤ)) * A) := H
    _ = A - (q ^ (2 * (n : ℤ) + 2) * q ^ (2 * (n : ℤ))) * A := by ring
    _ = _ := by rw [hpp]; ring

private theorem oddF_two (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    F q 2 (2 * n + 1) (n : ℤ) =
      (1 - oddP q n) * Upstream.finiteQPoch q (q ^ 2) n := by
  let A := Upstream.finiteQPoch q (q ^ 2) n
  have ha : F q 1 (2 * n) (n : ℤ) = A := (central q hq0 n).1
  have ha2 : F q 2 (2 * n) (n : ℤ) = A := central_two q hq0 n
  have hp : q ^ (2 * (n : ℤ) + 2) = oddP q n * q := by
    rw [oddP_zpow,
      show 2 * (n : ℤ) + 2 = (2 * (n : ℤ) + 1) + 1 by ring,
      zpow_add₀ hq0, zpow_one]
  have h4 : q * F q 4 (2 * n) ((n : ℤ) - 1) = -A := by
    have H := F_shift q hq0 1 (2 * n) (n : ℤ)
    change F q 1 (2 * n) (n : ℤ) =
      -(q ^ (1 : ℤ)) * F q 4 (2 * n) ((n : ℤ) - 1) at H
    rw [ha, zpow_one] at H
    linear_combination H
  have H := F_lower q hq0 2 (2 * n) (n : ℤ)
  rw [show 2 * (((2 * n : ℕ) : ℤ) + 1 - (n : ℤ)) =
      2 * (n : ℤ) + 2 by push_cast; ring] at H
  change F q 2 (2 * n + 1) (n : ℤ) =
    F q 2 (2 * n) (n : ℤ) +
      q ^ (2 * (n : ℤ) + 2) * F q 4 (2 * n) ((n : ℤ) - 1) at H
  rw [ha2, hp, mul_assoc, h4] at H
  change F q 2 (2 * n + 1) (n : ℤ) = (1 - oddP q n) * A
  calc
    _ = A + oddP q n * -A := H
    _ = _ := by ring

private theorem odd_euler_split (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1) =
      (1 - oddP q n ^ 2) *
        (Upstream.finiteQPoch q (q ^ 2) n *
          (Upstream.finiteQPoch (-q) (q ^ 2) n *
            Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)) := by
  have hp : q ^ 2 * (q ^ 2) ^ (2 * n) = oddP q n ^ 2 := by
    unfold oddP
    rw [show 2 * n = n * 2 by omega, pow_mul, mul_pow]
  rw [Upstream.finiteQPoch_succ, finite_split, hp]
  ring

private def oddK (q : ℂ) (h : ℤ) (n : ℕ) (k : ℤ) : ℂ :=
  if oddIndex k ≤ n then
    w q h k * (q ^ 2) ^ (n * (n + 1)) /
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - oddIndex k) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n + oddIndex k + 1))
  else 0

private theorem odd_gaussian (Q : ℂ) (n : ℕ) (k : ℤ) (hk : oddIndex k ≤ n) :
    gaussianZ Q (2 * n + 1) ((n : ℤ) - k) =
      Upstream.gaussianBinomial Q (2 * n + 1) (n - oddIndex k) := by
  by_cases h0 : 0 ≤ k
  · have hm := oddIndex_pos k h0
    rw [show (n : ℤ) - k = ((n - oddIndex k : ℕ) : ℤ) by omega]
    exact RNotesQseries.PartII.Ch07.gBz_natCast Q (2 * n + 1)
      (n - oddIndex k)
  · have hm := oddIndex_neg k (by omega)
    rw [gaussianZ_symm Q (2 * n + 1) ((n : ℤ) - k),
      show ((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) - k) =
        ((n - oddIndex k : ℕ) : ℤ) by push_cast; omega]
    exact RNotesQseries.PartII.Ch07.gBz_natCast Q (2 * n + 1)
      (n - oddIndex k)

private theorem odd_gaussian_zero (Q : ℂ) (n : ℕ) (k : ℤ)
    (hk : ¬ oddIndex k ≤ n) :
    gaussianZ Q (2 * n + 1) ((n : ℤ) - k) = 0 := by
  by_cases h0 : 0 ≤ k
  · have hm := oddIndex_pos k h0
    exact gz_neg Q (2 * n + 1) _ (by omega)
  · have hm := oddIndex_neg k (by omega)
    exact gz_gt Q (2 * n + 1) _ (by omega)

private theorem oddK_mul_euler (q : ℂ) (h : ℤ) (hq : ‖q‖ < 1)
    (n : ℕ) (k : ℤ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1) * oddK q h n k =
      (q ^ 2) ^ (n * (n + 1)) * ft q h (2 * n + 1) (n : ℤ) k := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  by_cases hk : oddIndex k ≤ n
  · have hprod :
        Upstream.gaussianBinomial (q ^ 2) (2 * n + 1) (n - oddIndex k) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - oddIndex k) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n + oddIndex k + 1) =
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1) := by
      have H := Upstream.gaussianBinomial_mul_finiteQPochhammer
        (q ^ 2) (2 * n + 1) (n - oddIndex k) (by omega)
      simpa only [RNotesQseries.qPoch_q_eq_qPochhammer,
        show 2 * n + 1 - (n - oddIndex k) = n + oddIndex k + 1 by omega] using H
    have hL := finiteEulerPochhammer_ne_zero (q ^ 2) hQ (n - oddIndex k)
    have hR := finiteEulerPochhammer_ne_zero (q ^ 2) hQ (n + oddIndex k + 1)
    rw [oddK, if_pos hk, ft, odd_gaussian _ _ _ hk, ← hprod]
    field_simp [hL, hR] <;> ring
  · rw [oddK, if_neg hk, ft, odd_gaussian_zero _ _ _ hk]
    ring

private theorem oddK_row_raw (q : ℂ) (h : ℤ) (hq : ‖q‖ < 1) (n : ℕ) :
    (∑' k : ℤ, oddK q h n k) =
      (q ^ 2) ^ (n * (n + 1)) * F q h (2 * n + 1) (n : ℤ) /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1) := by
  let E := Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n + 1)
  have hE : E ≠ 0 := finiteEulerPochhammer_ne_zero (q ^ 2)
    (norm_pow_disk q hq 2 (by norm_num)) (2 * n + 1)
  apply mul_left_cancel₀ hE
  calc
    _ = ∑' k : ℤ, E * oddK q h n k := by rw [tsum_mul_left]
    _ = ∑' k : ℤ, (q ^ 2) ^ (n * (n + 1)) * ft q h (2 * n + 1) (n : ℤ) k :=
      tsum_congr (oddK_mul_euler q h hq n)
    _ = (q ^ 2) ^ (n * (n + 1)) * F q h (2 * n + 1) (n : ℤ) := by
      rw [tsum_mul_left] <;> rfl
    _ = _ := by
      change _ = E * ((q ^ 2) ^ (n * (n + 1)) * F q h (2 * n + 1) (n : ℤ) / E)
      field_simp [hE] <;> ring

private theorem oddP_sq_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    1 - oddP q n ^ 2 ≠ 0 := by
  have hE := finiteEulerPochhammer_ne_zero (q ^ 2)
    (norm_pow_disk q hq 2 (by norm_num)) (2 * n + 1)
  intro h
  apply hE
  rw [odd_euler_split, h, zero_mul]

private theorem oddK_row_one (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (∑' k : ℤ, oddK q 1 n k) =
      q ^ (2 * n * (n + 1)) /
        (poch (-q) (q ^ 2) n * poch (q ^ 4) (q ^ 4) n) := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have h4 := norm_pow_disk q hq 4 (by norm_num)
  have hA := finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hQ n
  have hB := finiteQPoch_ne_zero_of_norm_lt_one (-q) (q ^ 2)
    (by simpa only [norm_neg] using hq) hQ n
  have hC := finiteEulerPochhammer_ne_zero (q ^ 4) h4 n
  have hP := oddP_sq_ne q hq n
  have hp : (q ^ 2) ^ (n * (n + 1)) = q ^ (2 * n * (n + 1)) := by
    rw [← pow_mul]
    congr 1 <;> ring
  rw [oddK_row_raw q 1 hq n, oddF_one q hq0 n, odd_euler_split, hp,
    poch_bridge (-q) (q ^ 2) n, poch_bridge (q ^ 4) (q ^ 4) n]
  field_simp [hA, hB, hC, hP] <;> ring

private theorem oddK_row_two (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (∑' k : ℤ, oddK q 2 n k) =
      q ^ (2 * n * (n + 1)) /
        (poch (-q) (q ^ 2) (n + 1) * poch (q ^ 4) (q ^ 4) n) := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  have h4 := norm_pow_disk q hq 4 (by norm_num)
  have hA := finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hQ n
  have hB := finiteQPoch_ne_zero_of_norm_lt_one (-q) (q ^ 2)
    (by simpa only [norm_neg] using hq) hQ n
  have hC := finiteEulerPochhammer_ne_zero (q ^ 4) h4 n
  have hP := oddP_sq_ne q hq n
  have hplus : 1 + oddP q n ≠ 0 := by
    intro H
    apply hP
    linear_combination (1 - oddP q n) * H
  have hp : (q ^ 2) ^ (n * (n + 1)) = q ^ (2 * n * (n + 1)) := by
    rw [← pow_mul]
    congr 1 <;> ring
  rw [oddK_row_raw q 2 hq n, oddF_two q hq0 n, odd_euler_split, hp,
    poch_bridge (-q) (q ^ 2) (n + 1), poch_bridge (q ^ 4) (q ^ 4) n,
    Upstream.finiteQPoch_succ (-q) (q ^ 2) n,
    show 1 - -q * (q ^ 2) ^ n = 1 + oddP q n by unfold oddP; ring]
  field_simp [hA, hB, hC, hP, hplus] <;> ring

private theorem odd_w_bound (q : ℂ) (hq : ‖q‖ < 1) (h k : ℤ)
    (hh : h = 1 ∨ h = 2) : ‖w q h k‖ ≤ 1 := by
  rcases hh with rfl | rfl
  · simpa only [w_neg, show (3 : ℤ) - 2 = 1 by norm_num] using
      norm_w_le_one q hq (-k)
  · exact norm_w_le_one q hq k

set_option maxHeartbeats 1000000 in
private theorem oddK_summable (q : ℂ) (hq : ‖q‖ < 1) (h : ℤ)
    (hh : h = 1 ∨ h = 2) :
    Summable (fun p : ℕ × ℤ => oddK q h p.1 p.2) := by
  have hQ := norm_pow_disk q hq 2 (by norm_num)
  obtain ⟨C, hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (q ^ 2) (q ^ 2) hQ (eulerPochhammerInfinity_ne_zero (q ^ 2) hQ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hm : Summable (fun p : ℕ × ℤ =>
      (C * C) * (‖q‖ ^ p.1 * ‖q‖ ^ oddIndex p.2)) :=
    (hg.mul_of_nonneg (odd_geo q hq) (fun _ => by positivity)
      (fun _ => by positivity)).mul_left _
  apply hm.of_norm_bounded
  rintro ⟨n,k⟩
  by_cases hk : oddIndex k ≤ n
  · have hnn : n ≤ n * (n + 1) := by nlinarith [Nat.zero_le n]
    have hp : ‖(q ^ 2) ^ (n * (n + 1))‖ ≤ ‖q‖ ^ n * ‖q‖ ^ oddIndex k := by
      rw [norm_pow, norm_pow, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    rw [oddK, if_pos hk, div_eq_mul_inv, mul_inv_rev]
    simp only [norm_mul]
    calc
      _ ≤ 1 * (‖q‖ ^ n * ‖q‖ ^ oddIndex k) * (C * C) := by
        gcongr <;> first
          | exact odd_w_bound q hq h k hh
          | exact hp
          | exact hC (n + oddIndex k + 1)
          | exact hC (n - oddIndex k)
          | positivity
      _ = _ := by ring
  · rw [oddK, if_neg hk, norm_zero]
    positivity

private theorem oddK_shift (q : ℂ) (h k : ℤ) (s : ℕ) :
    oddK q h (s + oddIndex k) k =
      (w q h k * (q ^ 2) ^ (oddIndex k * (oddIndex k + 1)) /
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * oddIndex k + 1)) *
      (((q ^ 2) ^ (2 * oddIndex k + 1)) ^ s * (q ^ 2) ^ (s ^ 2) /
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) s *
          Upstream.finiteQPoch ((q ^ 2) ^ (2 * oddIndex k + 1) * (q ^ 2)) (q ^ 2) s)) := by
  let m := oddIndex k
  let Q := q ^ 2
  change oddK q h (s + m) k =
    (w q h k * Q ^ (m * (m + 1)) / Upstream.finiteQPoch Q Q (2 * m + 1)) *
      ((Q ^ (2 * m + 1)) ^ s * Q ^ (s ^ 2) /
        (Upstream.finiteQPoch Q Q s *
          Upstream.finiteQPoch (Q ^ (2 * m + 1) * Q) Q s))
  unfold oddK
  rw [if_pos (show oddIndex k ≤ s + m by dsimp [m]; omega),
    show s + m - oddIndex k = s by dsimp [m]; omega,
    show s + m + oddIndex k + 1 = (2 * m + 1) + s by dsimp [m]; omega]
  change w q h k * Q ^ ((s + m) * (s + m + 1)) /
      (Upstream.finiteQPoch Q Q s * Upstream.finiteQPoch Q Q ((2 * m + 1) + s)) = _
  rw [finiteQPoch_add Q Q (2 * m + 1) s, mul_comm Q (Q ^ (2 * m + 1))]
  have hp : Q ^ ((s + m) * (s + m + 1)) =
      Q ^ (m * (m + 1)) * (Q ^ (2 * m + 1)) ^ s * Q ^ (s ^ 2) := by
    rw [show (s + m) * (s + m + 1) =
      m * (m + 1) + (2 * m + 1) * s + s ^ 2 by ring,
      pow_add Q (m * (m + 1) + (2 * m + 1) * s) (s ^ 2),
      pow_add Q (m * (m + 1)) ((2 * m + 1) * s),
      pow_mul Q (2 * m + 1) s]
  rw [hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem oddK_column (q : ℂ) (hq : ‖q‖ < 1) (h k : ℤ)
    (hs : Summable (fun n : ℕ => oddK q h n k)) :
    (∑' n : ℕ, oddK q h n k) =
      w q h k * (q ^ 2) ^ (oddIndex k * (oddIndex k + 1)) /
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  let m := oddIndex k
  let Q := q ^ 2
  let b := Q ^ (2 * m + 1)
  have hQ : ‖Q‖ < 1 := norm_pow_disk q hq 2 (by norm_num)
  have hbQ : ‖b * Q‖ < 1 := by
    dsimp [b]
    rw [← pow_succ, norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have hb (n : ℕ) : Upstream.finiteQPoch (b * Q) Q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (b * Q) Q hbQ hQ n
  have hzero : (∑ i ∈ Finset.range m, oddK q h i k) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [oddK, if_neg (show ¬ oddIndex k ≤ i by
      have hh := Finset.mem_range.mp hi
      dsimp [m] at hh
      omega)]
  have htail := hs.sum_add_tsum_nat_add m
  rw [hzero, zero_add] at htail
  have hsplit : qPochhammerInfinity Q Q =
      Upstream.finiteQPoch Q Q (2 * m + 1) * qPochhammerInfinity (b * Q) Q := by
    have H := qPochhammerInfinity_eq_finite_mul_shift Q Q hQ (2 * m + 1)
    change qPochhammerInfinity Q Q =
      Upstream.finiteQPoch Q Q (2 * m + 1) * qPochhammerInfinity (Q * b) Q at H
    rwa [mul_comm Q b] at H
  calc
    _ = ∑' s : ℕ, oddK q h (s + m) k := htail.symm
    _ = ∑' s : ℕ, (w q h k * Q ^ (m * (m + 1)) / Upstream.finiteQPoch Q Q (2 * m + 1)) *
          (b ^ s * Q ^ (s ^ 2) /
            (Upstream.finiteQPoch Q Q s * Upstream.finiteQPoch (b * Q) Q s)) :=
      tsum_congr (oddK_shift q h k)
    _ = (w q h k * Q ^ (m * (m + 1)) / Upstream.finiteQPoch Q Q (2 * m + 1)) *
        (qPochhammerInfinity (b * Q) Q)⁻¹ := by
      rw [tsum_mul_left, durfee b Q hQ hb]
    _ = _ := by
      change _ = w q h k * Q ^ (m * (m + 1)) / qPochhammerInfinity Q Q
      rw [hsplit]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem odd_w_theta (q : ℂ) (hq0 : q ≠ 0) (h k : ℤ) (a b : ℕ)
    (ha : (a : ℤ) = h + 4) (hab : (a : ℤ) + (b : ℤ) = 7) :
    w q h k * (q ^ 2) ^ (oddIndex k * (oddIndex k + 1)) =
      (-(q ^ a)) ^ (k * (k + 1) / 2) *
        (-(q ^ b)) ^ (k * (k - 1) / 2) := by
  have hs : (-1 : ℂ) ^ (tr k + k) * (-1 : ℂ) ^ tr k = (-1 : ℂ) ^ k := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show tr k + k + tr k = 2 * tr k + k by ring,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
    norm_num
  have hexp : 3 * tr k + h * k + 2 * (k * (k + 1)) =
      (a : ℤ) * (tr k + k) + (b : ℤ) * tr k := by
    calc
      _ = 7 * tr k + (h + 4) * k := by nlinarith only [tr_spec k]
      _ = ((a : ℤ) + (b : ℤ)) * tr k + (a : ℤ) * k := by rw [hab, ha]
      _ = _ := by ring
  rw [tr_forward k]
  change w q h k * (q ^ 2) ^ (oddIndex k * (oddIndex k + 1)) =
    (-(q ^ a)) ^ (tr k + k) * (-(q ^ b)) ^ tr k
  unfold w
  rw [← zpow_natCast (q ^ 2) (oddIndex k * (oddIndex k + 1)),
    pow_two_zpow, oddIndex_weight, mul_assoc, ← zpow_add₀ hq0, hexp]
  calc
    _ = ((-1 : ℂ) ^ (tr k + k) * (-1 : ℂ) ^ tr k) *
        (q ^ ((a : ℤ) * (tr k + k)) * q ^ ((b : ℤ) * tr k)) := by
      rw [hs, ← zpow_add₀ hq0]
    _ = _ := by
      rw [show -(q ^ a) = (-1 : ℂ) * q ^ (a : ℤ) by rw [zpow_natCast, neg_one_mul],
        show -(q ^ b) = (-1 : ℂ) * q ^ (b : ℤ) by rw [zpow_natCast, neg_one_mul],
        mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
      ring

set_option maxHeartbeats 1000000 in
private theorem oddK_total (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (h : ℤ) (hh : h = 1 ∨ h = 2) (a b : ℕ)
    (ha : (a : ℤ) = h + 4) (hab : (a : ℤ) + (b : ℤ) = 7) :
    (∑' n : ℕ, ∑' k : ℤ, oddK q h n k) =
      theta (-(q ^ a)) (-(q ^ b)) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hs := oddK_summable q hq h hh
  calc
    _ = ∑' k : ℤ, ∑' n : ℕ, oddK q h n k := by
      exact hs.tsum_comm.symm
    _ = ∑' k : ℤ, w q h k * (q ^ 2) ^ (oddIndex k * (oddIndex k + 1)) /
        qPochhammerInfinity (q ^ 2) (q ^ 2) :=
      tsum_congr fun k => oddK_column q hq h k (hs.prod_symm.prod_factor k)
    _ = _ := by
      simp only [div_eq_mul_inv, tsum_mul_right]
      apply congrArg (fun z : ℂ => z * (qPochhammerInfinity (q ^ 2) (q ^ 2))⁻¹)
      unfold theta
      exact tsum_congr (fun k => odd_w_theta q hq0 h k a b ha hab)

/-- First Rogers--Selberg identity in the chapter's notation. -/
theorem first (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) /
      (poch (-q) (q ^ 2) n * poch (q ^ 4) (q ^ 4) n)) =
      theta (-(q ^ 5)) (-(q ^ 2)) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    have hleft : (∑' n : ℕ, (0 : ℂ) ^ (2 * n * (n + 1)) /
        (poch (-(0 : ℂ)) ((0 : ℂ) ^ 2) n *
          poch ((0 : ℂ) ^ 4) ((0 : ℂ) ^ 4) n)) = 1 := by
      rw [tsum_eq_single 0]
      · simp [poch]
      · intro n hn
        have hn' : 0 < n := Nat.pos_of_ne_zero hn
        have hp : 2 * n * (n + 1) ≠ 0 := by positivity
        simp [hp]
    rw [hleft, theta_bridge]
    simp [ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor]
  · calc
      _ = ∑' n : ℕ, ∑' k : ℤ, oddK q 1 n k :=
        tsum_congr fun n => (oddK_row_one q hq hq0 n).symm
      _ = _ := oddK_total q hq hq0 1 (Or.inl rfl) 5 2 (by norm_num) (by norm_num)

/-- Third Rogers--Selberg identity in the chapter's notation. -/
theorem third (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (2 * n * (n + 1)) /
      (poch (-q) (q ^ 2) (n + 1) * poch (q ^ 4) (q ^ 4) n)) =
      theta (-(q ^ 6)) (-q) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  by_cases hq0 : q = 0
  · subst q
    have hleft : (∑' n : ℕ, (0 : ℂ) ^ (2 * n * (n + 1)) /
        (poch (-(0 : ℂ)) ((0 : ℂ) ^ 2) (n + 1) *
          poch ((0 : ℂ) ^ 4) ((0 : ℂ) ^ 4) n)) = 1 := by
      rw [tsum_eq_single 0]
      · simp [poch]
      · intro n hn
        have hn' : 0 < n := Nat.pos_of_ne_zero hn
        have hp : 2 * n * (n + 1) ≠ 0 := by positivity
        simp [hp]
    rw [hleft, theta_bridge]
    simp [ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor]
  · calc
      _ = ∑' n : ℕ, ∑' k : ℤ, oddK q 2 n k :=
        tsum_congr fun n => (oddK_row_two q hq hq0 n).symm
      _ = _ := by
        simpa only [pow_one] using
          oddK_total q hq hq0 2 (Or.inr rfl) 6 1 (by norm_num) (by norm_num)


end

end RNotes.PartI.Chapter11.Entry_11_4_1_RogersSelberg


