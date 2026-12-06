-- Prove2me | Definitions.hex_d5.hex_28.Def_RNotes_PartI_Chapter18_Entry_18_2_18
-- name    : RNotes_PartI_Chapter18_Entry_18_2_18
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:43:46.213915+00:00
-- url     : https://prove2.me/theorems/d528c1e4-505c-507b-82c6-7a86620e9ab7
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_18
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_18` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_18 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.18

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.18.
The statement is the proposition `RNotes.PartI.Chapter18.entry18` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_18

open RNotes RNotes.PartI.Chapter18


open scoped BigOperators
open RNotes.PartII.Chapter03.RamanujanOnePsiOne

noncomputable section

local notation "QP" => qPochhammerInfinity

private lemma disk_pow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma disk_sub_ne (z : ℂ) (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hz
  exact (lt_irrefl _ hz)

private lemma norm_of_cube_one (a : ℂ) (ha : a ^ 3 = 1) : ‖a‖ = 1 := by
  have h : ‖a‖ ^ 3 = 1 := by rw [← norm_pow, ha, norm_one]
  have hm : (‖a‖ - 1) * (‖a‖ ^ 2 + ‖a‖ + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hm with h0 | h0
  · linarith
  · nlinarith [norm_nonneg a, sq_nonneg ‖a‖]

private lemma third_roots :
    ∃ w v : ℂ, w + v = -1 ∧ w * v = 1 ∧
      ‖w‖ = 1 ∧ ‖v‖ = 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (by norm_num : 0 < 2)
  let w : ℂ := (r - 1) / 2
  let v : ℂ := -1 - w
  have hw : w ^ 2 + w + 1 = 0 := by
    dsimp [w]
    linear_combination (1 / 4 : ℂ) * hr
  have hv : v ^ 2 + v + 1 = 0 := by
    change (-1 - w) ^ 2 + (-1 - w) + 1 = 0
    linear_combination hw
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hv3 : v ^ 3 = 1 := by linear_combination (v - 1) * hv
  refine ⟨w, v, ?_, ?_, norm_of_cube_one w hw3, norm_of_cube_one v hv3⟩
  · change w + (-1 - w) = -1
    ring
  · change w * (-1 - w) = 1
    linear_combination -hw

private lemma cyclo_pair (w v x : ℂ) (hs : w + v = -1) (hp : w * v = 1) :
    (1 - w * x) * (1 - v * x) = 1 + x + x ^ 2 := by
  calc
    _ = 1 - (w + v) * x + (w * v) * x ^ 2 := by ring
    _ = _ := by rw [hs, hp]; ring

private lemma cubic_product (a Q w v : ℂ) (hQ : ‖Q‖ < 1)
    (hs : w + v = -1) (hp : w * v = 1) :
    QP a Q * QP (w * a) Q * QP (v * a) Q = QP (a ^ 3) (Q ^ 3) := by
  have h1 := (qPochhammer_converges a Q hQ).multipliable
  have h2 := (qPochhammer_converges (w * a) Q hQ).multipliable
  have h3 := (qPochhammer_converges (v * a) Q hQ).multipliable
  simp only [qPochhammerInfinity]
  rw [← h1.tprod_mul h2, ← (h1.mul h2).tprod_mul h3]
  apply tprod_congr
  intro n
  simp only [qPochhammerFactor]
  rw [show w * a * Q ^ n = w * (a * Q ^ n) by ring,
      show v * a * Q ^ n = v * (a * Q ^ n) by ring, mul_assoc,
      cyclo_pair w v (a * Q ^ n) hs hp,
      show (Q ^ 3) ^ n = (Q ^ n) ^ 3 by rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
  ring

private lemma psi_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    psi q = QP (q ^ 2) (q ^ 2) / QP q (q ^ 2) := by
  have hq2 := disk_pow q hq 2 (by decide)
  have hab : ‖q * (1 : ℂ)‖ < 1 := by simpa using hq
  have hs := thetaSummable_of_norm_mul_lt_one q 1 hab
  have htheta : ramanujanTheta q 1 = 2 * psi q := by
    unfold ramanujanTheta psi
    rw [← tsum_nat_add_neg_add_one
      (show Summable (ramanujanThetaTerm q 1) from hs)]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [ramanujanThetaTerm_natCast,
      show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
      ramanujanThetaTerm_neg_natCast]
    simp only [thetaNatTerm, mul_one, one_pow, one_mul, choose_two_succ,
      forward_triangular_eq_choose_add, pow_add]
    ring
  have hj := ramanujanTheta_eq_thetaProduct q 1 hq0 one_ne_zero hab
  rw [htheta, ramanujanThetaProduct] at hj
  simp only [mul_one] at hj
  have hshift : QP (-1) q = 2 * QP (-q) q := by
    simpa only [neg_mul, one_mul, sub_neg_eq_add,
      show (1 : ℂ) + 1 = 2 by norm_num] using
      qPochhammerInfinity_one_step (-1) q hq
  rw [hshift] at hj
  have he := qPochhammerInfinity_even_odd q q hq
  rw [show q * q = q ^ 2 by ring] at he
  have hm := qPochhammerInfinity_mul_neg q q hq
  have he0 := qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 2) hq2 hq2
  have ho0 := qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hc : QP (-q) q * QP q (q ^ 2) = 1 := by
    apply mul_right_cancel₀ he0
    calc
      _ = QP q q * QP (-q) q := by rw [he]; ring
      _ = QP (q ^ 2) (q ^ 2) := hm
      _ = _ := by ring
  calc
    psi q = QP (-q) q ^ 2 * QP q q := by
      linear_combination (1 / 2 : ℂ) * hj
    _ = QP (q ^ 2) (q ^ 2) / QP q (q ^ 2) := by
      apply (eq_div_iff ho0).2
      calc
        _ = (QP (-q) q * QP q (q ^ 2)) * (QP q q * QP (-q) q) := by ring
        _ = _ := by rw [hc, hm, one_mul]

private def rowTerm (q : ℂ) (r n : ℕ) : ℂ :=
  q ^ (6 * n + r) / (1 - q ^ (6 * n + r))

private def colTerm (q : ℂ) (r m : ℕ) : ℂ :=
  q ^ (r * (m + 1)) / (1 - q ^ (6 * (m + 1)))

private def lane (q : ℂ) (r : ℕ) (p : ℕ × ℕ) : ℂ :=
  q ^ ((6 * p.1 + r) * (p.2 + 1))

private lemma lane_summable (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) (hr : 0 < r) :
    Summable (lane q r) := by
  have hg : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hb : Summable (fun p : ℕ × ℕ => ‖q‖ ^ p.1 * ‖q‖ ^ p.2) :=
    hg.mul_of_nonneg hg (fun _ => pow_nonneg (norm_nonneg q) _)
      (fun _ => pow_nonneg (norm_nonneg q) _)
  apply hb.of_norm_bounded
  intro p
  have he : p.1 + p.2 ≤ (6 * p.1 + r) * (p.2 + 1) := by
    calc
      _ ≤ (p.1 + 1) * (p.2 + 1) := by
        rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one]
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  change ‖q ^ ((6 * p.1 + r) * (p.2 + 1))‖ ≤ ‖q‖ ^ p.1 * ‖q‖ ^ p.2
  rw [norm_pow, ← pow_add]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le he

private lemma lane_row (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) (hr : 0 < r) (n : ℕ) :
    (∑' m : ℕ, lane q r (n, m)) = rowTerm q r n := by
  have h := disk_pow q hq (6 * n + r) (by omega)
  calc
    _ = ∑' m : ℕ, q ^ (6 * n + r) * (q ^ (6 * n + r)) ^ m := by
      apply tsum_congr
      intro m
      simp only [lane, pow_mul, pow_succ']
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one h]
      unfold rowTerm
      ring

private lemma lane_col (q : ℂ) (hq : ‖q‖ < 1) (r m : ℕ) :
    (∑' n : ℕ, lane q r (n, m)) = colTerm q r m := by
  have h := disk_pow q hq (6 * (m + 1)) (by omega)
  calc
    _ = ∑' n : ℕ, q ^ (r * (m + 1)) * (q ^ (6 * (m + 1))) ^ n := by
      apply tsum_congr
      intro n
      simp only [lane]
      rw [Nat.add_mul, pow_add,
        show 6 * n * (m + 1) = 6 * (m + 1) * n by ring, pow_mul]
      ring
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one h]
      unfold colTerm
      ring

private lemma lambert_lane (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) (hr : 0 < r) :
    Summable (rowTerm q r) ∧ Summable (colTerm q r) ∧
      (∑' n : ℕ, rowTerm q r n) = ∑' m : ℕ, colTerm q r m := by
  have hs := lane_summable q hq r hr
  refine ⟨hs.prod.congr (lane_row q hq r hr),
    hs.prod_symm.prod.congr (lane_col q hq r), ?_⟩
  calc
    _ = ∑' n : ℕ, ∑' m : ℕ, lane q r (n, m) :=
      tsum_congr fun n => (lane_row q hq r hr n).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, lane q r (n, m) :=
      (Summable.tsum_comm (f := fun n m => lane q r (n, m)) hs).symm
    _ = _ := tsum_congr (lane_col q hq r)

private lemma shift_ratio (a Q : ℂ) (n : ℕ)
    (hD : Upstream.finiteQPoch (a * Q) Q n ≠ 0)
    (hf : 1 - a * Q ^ n ≠ 0) :
    Upstream.finiteQPoch a Q n / Upstream.finiteQPoch (a * Q) Q n =
      (1 - a) / (1 - a * Q ^ n) := by
  apply (div_eq_div_iff hD hf).2
  linear_combination -(finiteQPoch_parameter_shift a Q n)

private lemma pair_eval (w v y : ℂ) (hs : w + v = -1) (hp : w * v = 1)
    (hw : 1 - w * y ^ 2 ≠ 0) (hv : 1 - v * y ^ 2 ≠ 0)
    (hy : 1 - y ^ 6 ≠ 0) :
    (1 - w) / (1 - w * y ^ 2) * y +
      (1 - v) / (1 - v * y ^ 2) * y =
      3 * (y / (1 - y ^ 6) - y ^ 5 / (1 - y ^ 6)) := by
  have hn :
      (1 - w) * (1 - v * y ^ 2) + (1 - v) * (1 - w * y ^ 2) =
        3 * (1 + y ^ 2) := by
    calc
      _ = 2 - (w + v) - (w + v) * y ^ 2 + 2 * (w * v) * y ^ 2 := by ring
      _ = _ := by rw [hs, hp]; ring
  have hd := cyclo_pair w v (y ^ 2) hs hp
  have hd0 : 1 + y ^ 2 + (y ^ 2) ^ 2 ≠ 0 := by
    rw [← hd]
    exact mul_ne_zero hw hv
  calc
    _ = ((1 - w) * (1 - v * y ^ 2) + (1 - v) * (1 - w * y ^ 2)) * y /
        ((1 - w * y ^ 2) * (1 - v * y ^ 2)) := by
      rw [← add_mul, div_add_div _ _ hw hv]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hn, hd, ← sub_div, ← mul_div_assoc]
      apply (div_eq_div_iff hd0 hy).2
      ring

private lemma entry18_nonzero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    entry18 q := by
  intro _
  change psi q ^ 3 / psi (q ^ 3) =
    1 + 3 * (∑' n : ℕ, (rowTerm q 1 n - rowTerm q 5 n))
  obtain ⟨w, v, hsum, hmul, hwn, hvn⟩ := third_roots
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hmul
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hmul
  have hq2 := disk_pow q hq 2 (by decide)
  have hq3 := disk_pow q hq 3 (by decide)
  have hq6 := disk_pow q hq 6 (by decide)
  have hq20 := pow_ne_zero 2 hq0
  have hwq2 : ‖w * q ^ 2‖ < 1 := by simpa [norm_mul, hwn] using hq2
  have hvq2 : ‖v * q ^ 2‖ < 1 := by simpa [norm_mul, hvn] using hq2
  have hBA : w * q ^ 2 / w = q ^ 2 := by field_simp [hw0] <;> ring
  have hBAz : w * q ^ 2 / (w * q) = q := by
    field_simp [hw0, hq0] <;> ring
  have hQB : q ^ 2 / (w * q ^ 2) = v := by
    apply (div_eq_iff (mul_ne_zero hw0 hq20)).2
    calc
      _ = (w * v) * q ^ 2 := by rw [hmul, one_mul]
      _ = _ := by ring
  have hQA : q ^ 2 / w = v * q ^ 2 := by
    apply (div_eq_iff hw0).2
    calc
      _ = (w * v) * q ^ 2 := by rw [hmul, one_mul]
      _ = _ := by ring
  have hQAz : q ^ 2 / (w * q) = v * q := by
    apply (div_eq_iff (mul_ne_zero hw0 hq0)).2
    calc
      _ = (w * v) * q ^ 2 := by rw [hmul, one_mul]
      _ = _ := by ring
  have hdom : Domain w (w * q ^ 2) (q ^ 2) q :=
    ⟨hq2, hq, by rw [hBAz]; exact hq, hw0, mul_ne_zero hw0 hq20, hq20, hq0⟩
  have hden : DenominatorAdmissible w (w * q ^ 2) (q ^ 2) := by
    constructor
    · exact finiteQPoch_ne_zero_of_norm_lt_one _ _ hwq2 hq2
    · rw [hQA]
      exact finiteQPoch_ne_zero_of_norm_lt_one _ _ hvq2 hq2
  have hpos := positiveTerm_summable hdom hden
  have hneg := negativeTerm_summable hdom hden
  have hbil := onePsiOne hdom hden
  have hpair (m : ℕ) :
      positiveTerm w (w * q ^ 2) (q ^ 2) q (m + 1) +
        negativeTerm w (w * q ^ 2) (q ^ 2) q m =
        3 * (colTerm q 1 m - colTerm q 5 m) := by
    have hwf : 1 - w * (q ^ 2) ^ (m + 1) ≠ 0 := by
      apply disk_sub_ne
      rw [norm_mul, hwn, one_mul]
      exact disk_pow (q ^ 2) hq2 (m + 1) (by omega)
    have hvf : 1 - v * (q ^ 2) ^ (m + 1) ≠ 0 := by
      apply disk_sub_ne
      rw [norm_mul, hvn, one_mul]
      exact disk_pow (q ^ 2) hq2 (m + 1) (by omega)
    have hy6 : 1 - (q ^ (m + 1)) ^ 6 ≠ 0 :=
      disk_sub_ne _ (disk_pow _ (disk_pow q hq (m + 1) (by omega)) 6 (by decide))
    unfold positiveTerm negativeTerm colTerm
    rw [hQB, hQA, hBAz,
      shift_ratio w (q ^ 2) (m + 1) (hden.1 _) hwf,
      shift_ratio v (q ^ 2) (m + 1)
        (finiteQPoch_ne_zero_of_norm_lt_one _ _ hvq2 hq2 _) hvf,
      show (q ^ 2) ^ (m + 1) = (q ^ (m + 1)) ^ 2 by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm],
      one_mul, show q ^ (5 * (m + 1)) = (q ^ (m + 1)) ^ 5 by
        rw [← pow_mul, Nat.mul_comm],
      show q ^ (6 * (m + 1)) = (q ^ (m + 1)) ^ 6 by
        rw [← pow_mul, Nat.mul_comm]]
    refine pair_eval w v (q ^ (m + 1)) hsum hmul ?_ ?_ hy6
    · simpa only [show (q ^ (m + 1)) ^ 2 = (q ^ 2) ^ (m + 1) by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]] using hwf
    · simpa only [show (q ^ (m + 1)) ^ 2 = (q ^ 2) ^ (m + 1) by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]] using hvf
  have htail : Summable (fun m : ℕ =>
      positiveTerm w (w * q ^ 2) (q ^ 2) q (m + 1)) :=
    hpos.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hseries : positiveSeries w (w * q ^ 2) (q ^ 2) q +
      negativeSeries w (w * q ^ 2) (q ^ 2) q =
      1 + 3 * (∑' m : ℕ, (colTerm q 1 m - colTerm q 5 m)) := by
    unfold positiveSeries negativeSeries
    rw [hpos.tsum_eq_zero_add]
    have hzero : positiveTerm w (w * q ^ 2) (q ^ 2) q 0 = 1 := by
      simp [positiveTerm, Upstream.finiteQPoch_zero]
    rw [hzero, add_assoc, ← htail.tsum_add hneg, ← tsum_mul_left]
    exact congrArg (fun z : ℂ => 1 + z) (tsum_congr hpair)
  have hc1 := cubic_product q (q ^ 2) w v hq2 hsum hmul
  have hc2 := cubic_product (q ^ 2) (q ^ 2) w v hq2 hsum hmul
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring] at hc1 hc2
  have he0 := qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 2) hq2 hq2
  have ho0 := qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have he60 := qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 6) (q ^ 6) hq6 hq6
  have ho30 := qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 3) (q ^ 6) hq3 hq6
  have hc1' : QP (w * q) (q ^ 2) * QP (v * q) (q ^ 2) =
      QP (q ^ 3) (q ^ 6) / QP q (q ^ 2) := by
    apply (eq_div_iff ho0).2
    linear_combination hc1
  have hc2' : QP (w * q ^ 2) (q ^ 2) * QP (v * q ^ 2) (q ^ 2) =
      QP (q ^ 6) (q ^ 6) / QP (q ^ 2) (q ^ 2) := by
    apply (eq_div_iff he0).2
    linear_combination hc2
  have hprod : productValue w (w * q ^ 2) (q ^ 2) q =
      psi q ^ 3 / psi (q ^ 3) := by
    calc
      _ = QP (q ^ 2) (q ^ 2) ^ 2 *
            (QP (w * q) (q ^ 2) * QP (v * q) (q ^ 2)) /
          ((QP (w * q ^ 2) (q ^ 2) * QP (v * q ^ 2) (q ^ 2)) *
            QP q (q ^ 2) ^ 2) := by
        unfold productValue
        rw [hBA, hQAz, hQA, hBAz]
        congr 1 <;> ring
      _ = _ := by
        rw [hc1', hc2', psi_product q hq hq0,
          psi_product (q ^ 3) hq3 (pow_ne_zero 3 hq0),
          show (q ^ 3) ^ 2 = q ^ 6 by ring]
        field_simp [he0, ho0, he60, ho30] <;> ring
  rw [hseries, hprod] at hbil
  have h1 := lambert_lane q hq 1 (by decide)
  have h5 := lambert_lane q hq 5 (by decide)
  rw [h1.1.tsum_sub h5.1, h1.2.2, h5.2.2,
    ← h1.2.1.tsum_sub h5.2.1]
  exact hbil.symm

private lemma psi_zero : psi 0 = 1 := by
  unfold psi
  rw [tsum_eq_single 0]
  · norm_num
  · intro n hn
    have hp : n * (n + 1) / 2 ≠ 0 := by
      rw [forward_triangular_eq_choose_add]
      omega
    exact zero_pow hp

end

/-- Entry 18.2.18: `entry18` holds for all parameters. -/
theorem entry_18_2_18 (q : ℂ) : RNotes.PartI.Chapter18.entry18 q := by
  by_cases hq0 : q = 0
  · subst q
    intro _
    change psi 0 ^ 3 / psi ((0 : ℂ) ^ 3) =
      1 + 3 * (∑' n : ℕ, (rowTerm 0 1 n - rowTerm 0 5 n))
    have hz (n : ℕ) : rowTerm 0 1 n - rowTerm 0 5 n = 0 := by
      unfold rowTerm
      simp [zero_pow (show 6 * n + 1 ≠ 0 by omega),
        zero_pow (show 6 * n + 5 ≠ 0 by omega)]
    simp only [hz, tsum_zero, mul_zero, add_zero, zero_pow (by decide : (3 : ℕ) ≠ 0),
      psi_zero, one_pow, div_one]
  · intro hq
    exact entry18_nonzero q hq hq0 hq

end RNotes.PartI.Chapter18.Entry_18_2_18


