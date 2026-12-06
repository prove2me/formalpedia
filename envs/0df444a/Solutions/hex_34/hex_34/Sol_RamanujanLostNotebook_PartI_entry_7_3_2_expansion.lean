-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_3_2_expansion
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T22:03:39.742604+00:00
-- url     : https://prove2.me/submissions/f6fd4c03-87ae-41b2-adc6-c7b2341b2c22

import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_0a.hex_42.Def_RamanujanLostNotebook_PartI_ch07_ch07Chi4
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_2d.hex_ce.Def_RamanujanLostNotebook_PartI_ch07_ch07L
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_9c.hex_b7.Def_RamanujanLostNotebook_PartI_ch07_ch07MinusDenominator
import Definitions.hex_5a.hex_22.Def_RamanujanLostNotebook_PartI_ch07_ch07MinusNumerator
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_83.hex_35.Def_RamanujanLostNotebook_PartI_ch07_ch07OddG
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_00.hex_a9.Def_RamanujanLostNotebook_PartI_ch07_ch07PochConverges
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_8b.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Zeta
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_be.hex_b2.Def_RNotes_PartI_Chapter07_Entry_7_3_2
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_3_2_expansion`

Title: Continued fraction with all-orders even expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.3.2, p. 189, eq. (7.3.11).
Follows from: no rnote theorem. The matching statement def is `RNotes.PartI.Chapter07.Entry_7_3_2.part01LiteralStatement` (module `RNotes.PartI.Chapter07.Entry_7_3_2`), which rnote does not prove, not even conditionally; `RNotes.PartI.Chapter07.Entry_7_3_2_Proof` proves only the three coefficient values.
Difference: rnote does not prove this node: the continued fraction to q-product identity and the all-orders even expansion are open there.
Difference: continued fraction: platform `ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 4 x) v` (forward continuants, partial numerators -1, denominators e^(nx) + e^(-nx), eventual nonzero continuant denominators, complex limit); rnote `RNotes.PartI.Chapter07.Entry_7_3_2.continuedFraction x = limUnder atTop (fun n => 1 / tail x n 0)` (backward real tails of the same printed fraction). Agreement of the finite approximants is unchecked, and rnote's limUnder
carries no convergence claim, while the platform asserts convergence.
Difference: platform fixes G as `ch07OddG 4 ch07Chi4 x` (log of the character product `ch07Product` minus the log(4x) and log Gamma normalizations), so the node asserts that the continued fraction equals (q^3;q^4)∞/(q;q^4)∞ (hand computation from the definitions, unchecked) with q = e^(-x) for every x > 0, together with product convergence and positivity (`ch07PochConverges 4 x`); rnote's G is existential and its identity is needed only eventually as x tends to 0
from the right.
Difference: expansion indexing: platform sums n in `Finset.Icc 1 N` of `ch07Coefficient 4 ch07Chi4 (2n) * x^(2n)` with error o(x^(2N)) for N ≥ 1; rnote `RNotes.PartI.Chapter07.Entry_7_3_2.HasEvenExpansion` sums n in `Finset.range (N+1)` of `coefficient (2n+2) * x^(2n+2)` with error o(x^(2N+2)) for all N; the same family after N to N+1.
Difference: coefficient definitions differ in the zeta and L series as in `entry_7_3_2_a2`.
Difference: rnote's statement def also contains the three coefficient values; the node does not.
Difference: normalization: platform divides by `2 * Real.sqrt x`, rnote multiplies the continued fraction by `2 * Real.sqrt x`; the same identity.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI
open scoped Topology BigOperators

noncomputable section

private abbrev p732P (a b : ℝ) (n : ℕ) : ℝ :=
  RNotes.Upstream.finiteQPoch a b n

private lemma p732P_succ (a b : ℝ) (n : ℕ) :
    p732P a b (n + 1) = p732P a b n * (1 - a * b ^ n) :=
  RNotes.Upstream.finiteQPoch_succ a b n

private lemma p732P_succ_head (a b : ℝ) (n : ℕ) :
    p732P a b (n + 1) = (1 - a) * p732P (a * b) b n :=
  RNotes.finiteQPoch_succ_head a b n

private def p732Inf (a b : ℝ) : ℝ :=
  ∏' j : ℕ, (1 - a * b ^ j)

private lemma p732_factor_pos (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (j : ℕ) : 0 < 1 - a * b ^ j := by
  have h := mul_le_mul_of_nonneg_left (show b ^ j ≤ 1 from pow_le_one₀ hb.le hb1.le) ha
  linarith

private lemma p732_prod_log (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) ∧
      HasProd (fun j : ℕ => 1 - a * b ^ j)
        (Real.exp (∑' j : ℕ, Real.log (1 - a * b ^ j))) := by
  have hg : Summable (fun j : ℕ => a * b ^ j) :=
    (summable_geometric_of_lt_one hb.le hb1).mul_left a
  have hl : Summable (fun j : ℕ => Real.log (1 - a * b ^ j)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg.neg
  exact ⟨hl, Real.hasProd_of_hasSum_log (p732_factor_pos a b ha ha1 hb hb1) hl.hasSum⟩

private lemma p732_inf_pos (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) : 0 < p732Inf a b := by
  unfold p732Inf
  rw [(p732_prod_log a b ha ha1 hb hb1).2.tprod_eq]
  exact Real.exp_pos _

private lemma p732_inf_hasProd (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    HasProd (fun j : ℕ => 1 - a * b ^ j) (p732Inf a b) :=
  (p732_prod_log a b ha ha1 hb hb1).2.multipliable.hasProd

private lemma p732_inf_cast (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    HasProd (fun j : ℕ => (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j)
      (p732Inf a b : ℂ) := by
  refine ((p732_inf_hasProd a b ha ha1 hb hb1).map
    Complex.ofRealHom Complex.continuous_ofReal).congr_fun ?_
  intro j
  change (1 : ℂ) - (a : ℂ) * (b : ℂ) ^ j =
    ((1 - a * b ^ j : ℝ) : ℂ)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_pow]

private lemma p732_inf_head (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    p732Inf a b = (1 - a) * p732Inf (a * b) b := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb.le
  have hab1 : a * b < 1 :=
    ((mul_le_mul_of_nonneg_left hb1.le ha).trans_eq (mul_one a)).trans_lt ha1
  have htail : HasProd (fun j : ℕ => 1 - a * b ^ (j + 1)) (p732Inf (a * b) b) := by
    refine (p732_inf_hasProd (a * b) b hab hab1 hb hb1).congr_fun ?_
    intro j
    change 1 - a * b ^ (j + 1) = 1 - (a * b) * b ^ j
    simp only [pow_succ' b j, mul_assoc]
  have hsplit := tprod_eq_zero_mul'
    (f := fun j : ℕ => 1 - a * b ^ j) htail.multipliable
  calc
    p732Inf a b = (1 - a * b ^ 0) * (∏' j : ℕ, (1 - a * b ^ (j + 1))) := by
      unfold p732Inf
      exact hsplit
    _ = _ := by rw [htail.tprod_eq, pow_zero, mul_one]

private lemma p732_poch_bridge (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    (qPochInf (a : ℂ) (b : ℂ)).re = p732Inf a b := by
  unfold qPochInf
  rw [(p732_inf_cast a b ha ha1 hb hb1).tprod_eq, Complex.ofReal_re]

private lemma p732_exp_pow (x : ℝ) (r : ℕ) :
    Real.exp (-(r : ℝ) * x) = Real.exp (-x) ^ r := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private lemma p732_disk (q : ℝ) (hq : 0 < q) (h1 : q < 1) (n : ℕ)
    (hn : n ≠ 0) : q ^ n < 1 :=
  pow_lt_one₀ hq.le h1 hn

theorem entry_7_3_2_poch_converges (x : ℝ) (hx : 0 < x) :
    ch07PochConverges 4 x := by
  intro r hr
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have h1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  have h4 := p732_disk q hq h1 4 (by decide)
  have hra := p732_disk q hq h1 r hr0
  have hp := p732_inf_cast (q ^ r) (q ^ 4) (pow_nonneg hq.le _) hra
    (pow_pos hq _) h4
  constructor
  · rw [p732_exp_pow x r, p732_exp_pow x 4]
    exact hp.multipliable
  · unfold ch07Poch
    rw [p732_exp_pow x r, p732_exp_pow x 4]
    rw [p732_poch_bridge _ _ (pow_nonneg hq.le _) hra (pow_pos hq _) h4]
    exact p732_inf_pos _ _ (pow_nonneg hq.le _) hra (pow_pos hq _) h4

private lemma p732_fin_bounds (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (n : ℕ) :
    0 < p732P a b n ∧ p732P a b n ≤ 1 := by
  induction n with
  | zero => simp [p732P, RNotes.Upstream.finiteQPoch_zero]
  | succ n ih =>
      change 0 < RNotes.Upstream.finiteQPoch a b (n + 1) ∧
        RNotes.Upstream.finiteQPoch a b (n + 1) ≤ 1
      rw [RNotes.Upstream.finiteQPoch_succ]
      have hp := p732_factor_pos a b ha ha1 hb hb1 n
      have hf : 1 - a * b ^ n ≤ 1 := by
        linarith [mul_nonneg ha (pow_nonneg hb.le n)]
      exact ⟨mul_pos ih.1 hp,
        (mul_le_mul ih.2 hf hp.le zero_le_one).trans_eq (one_mul 1)⟩

private lemma p732_fin_lim (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    Tendsto (p732P a b) atTop (nhds (p732Inf a b)) := by
  have h := (p732_inf_hasProd a b ha ha1 hb hb1).tendsto_prod_nat
  have he (n : ℕ) :
      (∏ i ∈ Finset.range n, (1 - a * b ^ i)) = p732P a b n :=
    (RNotes.finiteQPoch_eq_prod_range a b n).symm
  exact h.congr he

private lemma p732_fin_cast (a b : ℝ) (n : ℕ) :
    (p732P a b n : ℂ) = RNotes.Upstream.finiteQPoch (a : ℂ) (b : ℂ) n := by
  induction n with
  | zero => simp only [p732P, RNotes.Upstream.finiteQPoch_zero, Complex.ofReal_one]
  | succ n ih =>
      simp only [p732P, RNotes.Upstream.finiteQPoch_succ, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
      rw [ih]

private lemma p732_inv_bound (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (p732P (q ^ 2) (q ^ 2) n)⁻¹ ≤ C := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have hQ : ‖((q ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg q)]
    exact h2
  obtain ⟨C, hC0, hC⟩ :=
    RNotes.PartII.Chapter07.EulerExpansion.inv_bound ((q ^ 2 : ℝ) : ℂ) hQ
  refine ⟨C, hC0, ?_⟩
  intro n
  have hp := (p732_fin_bounds (q ^ 2) (q ^ 2) (sq_nonneg q) h2
    (pow_pos hq _) h2 n).1
  simpa only [← p732_fin_cast, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)] using hC n

-- The variable w here is z^2 in F_a(z) in the mathematical reduction.
private def p732W (q w : ℝ) (n : ℕ) : ℝ :=
  q ^ (n * (n - 1)) * w ^ n / p732P (q ^ 2) (q ^ 2) n

private def p732Term (q a w : ℝ) (n : ℕ) : ℝ :=
  p732W q w n * p732P a (q ^ 2) n

private def p732F (q a w : ℝ) : ℝ :=
  ∑' n : ℕ, p732Term q a w n

private lemma p732_w_nonneg (q w : ℝ) (hq : 0 < q) (h1 : q < 1)
    (hw : 0 ≤ w) (n : ℕ) : 0 ≤ p732W q w n := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have hd := (p732_fin_bounds (q ^ 2) (q ^ 2) (sq_nonneg q) h2
    (pow_pos hq _) h2 n).1
  unfold p732W
  positivity

private lemma p732_term_nonneg (q a w : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hw : 0 ≤ w) (n : ℕ) :
    0 ≤ p732Term q a w n := by
  have h2 := p732_disk q hq h1 2 (by decide)
  exact mul_nonneg (p732_w_nonneg q w hq h1 hw n)
    (p732_fin_bounds a (q ^ 2) ha ha1 (pow_pos hq _) h2 n).1.le

private lemma p732_major_summable (q : ℝ) (hq : 0 < q) (h1 : q < 1) (C : ℝ) :
    Summable (fun n : ℕ => C * q ^ (n * (n - 1))) := by
  apply (summable_nat_add_iff 1).1
  have hg := summable_geometric_of_lt_one hq.le h1
  have hs : Summable (fun n : ℕ => |C| * q ^ n) := hg.mul_left _
  apply hs.of_norm_bounded
  intro n
  rw [norm_mul, Real.norm_eq_abs C, norm_pow, Real.norm_eq_abs q, abs_of_pos hq]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
  apply pow_le_pow_of_le_one hq.le h1.le
  have hh := Nat.mul_le_mul_right n (show 1 ≤ n + 1 by omega)
  simpa using hh

private lemma p732_term_bound (q a w C : ℝ)
    (hq : 0 < q) (h1 : q < 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hC : ∀ n : ℕ, (p732P (q ^ 2) (q ^ 2) n)⁻¹ ≤ C) (n : ℕ) :
    ‖p732Term q a w n‖ ≤ C * q ^ (n * (n - 1)) := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have hd := (p732_fin_bounds (q ^ 2) (q ^ 2) (sq_nonneg q) h2
    (pow_pos hq _) h2 n).1
  have ha' := p732_fin_bounds a (q ^ 2) ha ha1 (pow_pos hq _) h2 n
  have hp : 0 ≤ q ^ (n * (n - 1)) := pow_nonneg hq.le _
  have hi : 0 ≤ (p732P (q ^ 2) (q ^ 2) n)⁻¹ := inv_nonneg.mpr hd.le
  rw [Real.norm_eq_abs, abs_of_nonneg (p732_term_nonneg q a w hq h1 ha ha1 hw n)]
  unfold p732Term p732W
  rw [div_eq_mul_inv]
  calc
    _ ≤ q ^ (n * (n - 1)) * 1 * C * 1 :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hw hw1) hp)
          (hC n) hi (by positivity)) ha'.2 ha'.1.le
        (by have := hi.trans (hC n); positivity)
    _ = _ := by ring

private lemma p732_summable (q a w : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    Summable (p732Term q a w) := by
  obtain ⟨C, _, hC⟩ := p732_inv_bound q hq h1
  exact (p732_major_summable q hq h1 C).of_norm_bounded
    (p732_term_bound q a w C hq h1 ha ha1 hw hw1 hC)

private lemma p732_term_zero (q a w : ℝ) : p732Term q a w 0 = 1 := by
  simp [p732Term, p732W, p732P, RNotes.Upstream.finiteQPoch_zero]

private lemma p732_F_ge_one (q a w : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    1 ≤ p732F q a w := by
  unfold p732F
  rw [(p732_summable q a w hq h1 ha ha1 hw hw1).tsum_eq_zero_add,
    p732_term_zero]
  have h : 0 ≤ ∑' n : ℕ, p732Term q a w (n + 1) :=
    tsum_nonneg (fun n => p732_term_nonneg q a w hq h1 ha ha1 hw _)
  linarith

private lemma p732_F_mono (q a w v : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hw : 0 ≤ w) (hwv : w ≤ v) (hv : v ≤ 1) :
    p732F q a w ≤ p732F q a v := by
  have hv0 := hw.trans hwv
  have h2 := p732_disk q hq h1 2 (by decide)
  unfold p732F
  apply (p732_summable q a w hq h1 ha ha1 hw (hwv.trans hv)).tsum_le_tsum _
    (p732_summable q a v hq h1 ha ha1 hv0 hv)
  intro n
  unfold p732Term p732W
  have hd := (p732_fin_bounds (q ^ 2) (q ^ 2) (sq_nonneg q) h2
    (pow_pos hq _) h2 n).1
  apply mul_le_mul_of_nonneg_right _
    (p732_fin_bounds a (q ^ 2) ha ha1 (pow_pos hq _) h2 n).1.le
  apply (div_le_div_iff_of_pos_right hd).2
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hwv _) (pow_nonneg hq.le _)

private lemma p732_weight_mul (q v w : ℝ) (n : ℕ) :
    p732W q (v * w) n = v ^ n * p732W q w n := by
  unfold p732W
  rw [mul_pow]
  ring

private lemma p732_weight_step (q w : ℝ) (hq : 0 < q) (h1 : q < 1) (n : ℕ) :
    p732W q w (n + 1) * (1 - (q ^ 2) ^ (n + 1)) =
      w * p732W q (q ^ 2 * w) n := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have hd := (p732_fin_bounds (q ^ 2) (q ^ 2) (sq_nonneg q) h2
    (pow_pos hq _) h2 n).1
  have hf : 0 < 1 - (q ^ 2) ^ (n + 1) :=
    sub_pos.mpr (pow_lt_one₀ (sq_nonneg q) h2 (by omega))
  have he : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ k => simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  unfold p732W
  rw [show p732P (q ^ 2) (q ^ 2) (n + 1) =
    p732P (q ^ 2) (q ^ 2) n * (1 - (q ^ 2) ^ (n + 1)) by
      rw [p732P_succ (q ^ 2) (q ^ 2) n, pow_succ' (q ^ 2) n]]
  rw [he, pow_add, pow_mul q 2 n, mul_pow, pow_succ w n]
  field_simp [hd.ne', hf.ne'] <;> ring

private lemma p732_diff_shift (f g h : ℕ → ℝ) (hf : Summable f)
    (hg : Summable g) (h0 : f 0 = g 0)
    (he : ∀ n : ℕ, f (n + 1) - g (n + 1) = h n) :
    (∑' n : ℕ, f n) - (∑' n : ℕ, g n) = ∑' n : ℕ, h n := by
  rw [← hf.tsum_sub hg, (hf.sub hg).tsum_eq_zero_add]
  simp only [h0, sub_self, zero_add]
  exact tsum_congr he

-- Shift the series argument, using the head-factor recurrence.
private lemma p732_F_w_shift (q a w : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    p732F q a w - p732F q a (q ^ 2 * w) =
      w * (1 - a) * p732F q (a * q ^ 2) (q ^ 2 * w) := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have hw' : 0 ≤ q ^ 2 * w := by positivity
  have hw'1 : q ^ 2 * w ≤ 1 := by
    exact (mul_le_mul h2.le hw1 hw zero_le_one).trans_eq (one_mul 1)
  unfold p732F
  rw [← tsum_mul_left]
  apply p732_diff_shift _ _ _
    (p732_summable q a w hq h1 ha ha1 hw hw1)
    (p732_summable q a (q ^ 2 * w) hq h1 ha ha1 hw' hw'1)
    (by rw [p732_term_zero, p732_term_zero])
  intro n
  unfold p732Term
  rw [p732_weight_mul q (q ^ 2) w (n + 1)]
  calc
    _ = (p732W q w (n + 1) * (1 - (q ^ 2) ^ (n + 1))) *
        p732P a (q ^ 2) (n + 1) := by ring
    _ = _ := by
      rw [p732_weight_step q w hq h1,
        p732P_succ_head a (q ^ 2) n]
      ring

private lemma p732_F_coeff_shift (q a w : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    p732F q a w - a * p732F q a (q ^ 2 * w) =
      (1 - a) * p732F q (a * q ^ 2) w := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have hw' : 0 ≤ q ^ 2 * w := by positivity
  have hw'1 : q ^ 2 * w ≤ 1 :=
    (mul_le_mul h2.le hw1 hw zero_le_one).trans_eq (one_mul 1)
  unfold p732F
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (p732_summable q a w hq h1 ha ha1 hw hw1).tsum_sub
      ((p732_summable q a (q ^ 2 * w) hq h1 ha ha1 hw' hw'1).mul_left a)]
  apply tsum_congr
  intro n
  unfold p732Term
  rw [p732_weight_mul q (q ^ 2) w n]
  have hp := RNotes.finiteQPoch_parameter_shift a (q ^ 2) n
  linear_combination -(p732W q w n) * hp

theorem entry_7_3_2_series_recurrence (q a w : ℝ)
    (hq : 0 < q) (h1 : q < 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    p732F q a w = (1 + w) * p732F q a (q ^ 2 * w) -
      a * w * p732F q a (q ^ 2 * (q ^ 2 * w)) := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have hw' : 0 ≤ q ^ 2 * w := by positivity
  have hw'1 : q ^ 2 * w ≤ 1 :=
    (mul_le_mul h2.le hw1 hw zero_le_one).trans_eq (one_mul 1)
  have hs := p732_F_w_shift q a w hq h1 ha ha1 hw hw1
  have ht := p732_F_coeff_shift q a (q ^ 2 * w) hq h1 ha ha1 hw' hw'1
  linear_combination hs - w * ht

-- Two contiguous relations give the product evaluation without a double sum.
private lemma p732_F_a_shift (q a w : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    p732F q a w - p732F q (a * q ^ 2) w =
      -(a * w) * p732F q (a * q ^ 2) (q ^ 2 * w) := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have ha' : 0 ≤ a * q ^ 2 := by positivity
  have ha'1 : a * q ^ 2 < 1 :=
    ((mul_le_mul_of_nonneg_left h2.le ha).trans_eq (mul_one a)).trans_lt ha1
  unfold p732F
  rw [← tsum_mul_left]
  apply p732_diff_shift _ _ _
    (p732_summable q a w hq h1 ha ha1 hw hw1)
    (p732_summable q (a * q ^ 2) w hq h1 ha' ha'1 hw hw1)
    (by rw [p732_term_zero, p732_term_zero])
  intro n
  unfold p732Term
  rw [p732P_succ_head a (q ^ 2) n,
    p732P_succ (a * q ^ 2) (q ^ 2) n]
  have hp : a * q ^ 2 * (q ^ 2) ^ n = a * (q ^ 2) ^ (n + 1) := by
    rw [pow_succ']; ring
  rw [hp]
  calc
    _ = -a * (p732W q w (n + 1) * (1 - (q ^ 2) ^ (n + 1))) *
        p732P (a * q ^ 2) (q ^ 2) n := by ring
    _ = _ := by rw [p732_weight_step q w hq h1]; ring

private lemma p732_F_aw_shift (q a w : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    p732F q (a * q ^ 2) w - p732F q a (q ^ 2 * w) =
      w * p732F q (a * q ^ 2) (q ^ 2 * w) := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have ha' : 0 ≤ a * q ^ 2 := by positivity
  have ha'1 : a * q ^ 2 < 1 :=
    ((mul_le_mul_of_nonneg_left h2.le ha).trans_eq (mul_one a)).trans_lt ha1
  have hw' : 0 ≤ q ^ 2 * w := by positivity
  have hw'1 : q ^ 2 * w ≤ 1 :=
    (mul_le_mul h2.le hw1 hw zero_le_one).trans_eq (one_mul 1)
  unfold p732F
  rw [← tsum_mul_left]
  apply p732_diff_shift _ _ _
    (p732_summable q (a * q ^ 2) w hq h1 ha' ha'1 hw hw1)
    (p732_summable q a (q ^ 2 * w) hq h1 ha ha1 hw' hw'1)
    (by rw [p732_term_zero, p732_term_zero])
  intro n
  unfold p732Term
  rw [p732_weight_mul q (q ^ 2) w (n + 1),
    p732P_succ_head a (q ^ 2) n,
    p732P_succ (a * q ^ 2) (q ^ 2) n]
  have hp : a * q ^ 2 * (q ^ 2) ^ n = a * (q ^ 2) ^ (n + 1) := by
    rw [pow_succ']; ring
  rw [hp]
  calc
    _ = (p732W q w (n + 1) * (1 - (q ^ 2) ^ (n + 1))) *
        p732P (a * q ^ 2) (q ^ 2) n := by ring
    _ = _ := by rw [p732_weight_step q w hq h1]; ring

private def p732S (q a : ℝ) : ℝ := p732F q a (q ^ 2)

private lemma p732_S_step (q a : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) :
    p732S q a = (1 - a * q ^ 2) * p732S q (a * q ^ 4) := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have ha' : 0 ≤ a * q ^ 2 := by positivity
  have ha'1 : a * q ^ 2 < 1 :=
    ((mul_le_mul_of_nonneg_left h2.le ha).trans_eq (mul_one a)).trans_lt ha1
  have hA := p732_F_a_shift q a (q ^ 2) hq h1 ha ha1 (sq_nonneg q) h2.le
  have hB := p732_F_a_shift q (a * q ^ 2) (q ^ 2) hq h1 ha' ha'1 (sq_nonneg q) h2.le
  have hC := p732_F_aw_shift q (a * q ^ 2) (q ^ 2) hq h1 ha' ha'1 (sq_nonneg q) h2.le
  rw [show a * q ^ 2 * q ^ 2 = a * q ^ 4 by ring] at hB hC
  unfold p732S
  linear_combination hA + hB + a * q ^ 2 * hC

private lemma p732_cont_fin (b : ℝ) (n : ℕ) :
    Continuous (fun a : ℝ => p732P a b n) := by
  induction n with
  | zero =>
      simp only [p732P, RNotes.Upstream.finiteQPoch_zero]
      exact continuous_const
  | succ n ih =>
      simp only [p732P, RNotes.Upstream.finiteQPoch_succ]
      exact ih.mul (continuous_const.sub (continuous_id.mul_const _))

private lemma p732_S_limit (q a : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun N : ℕ => p732S q (a * (q ^ 4) ^ N)) atTop
      (nhds (p732S q 0)) := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have h4 := p732_disk q hq h1 4 (by decide)
  have hlim : Tendsto (fun N : ℕ => a * (q ^ 4) ^ N) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq.le 4) h4).const_mul a
  obtain ⟨C, _, hC⟩ := p732_inv_bound q hq h1
  unfold p732S p732F
  apply tendsto_tsum_of_dominated_convergence (p732_major_summable q hq h1 C)
  · intro n
    unfold p732Term
    exact ((p732_cont_fin (q ^ 2) n).continuousAt.tendsto.comp hlim).const_mul _
  · apply Eventually.of_forall
    intro N n
    have haN : 0 ≤ a * (q ^ 4) ^ N := by positivity
    have haN1 : a * (q ^ 4) ^ N < 1 :=
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ (pow_nonneg hq.le 4) h4.le) ha).trans_eq
        (mul_one a)).trans_lt ha1
    exact p732_term_bound q _ (q ^ 2) C hq h1 haN haN1 (sq_nonneg q) h2.le hC n

private lemma p732_S_eval (q a : ℝ) (hq : 0 < q) (h1 : q < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) :
    p732S q a = p732Inf (a * q ^ 2) (q ^ 4) * p732S q 0 := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have h4 := p732_disk q hq h1 4 (by decide)
  have ha' : 0 ≤ a * q ^ 2 := by positivity
  have ha'1 : a * q ^ 2 < 1 :=
    ((mul_le_mul_of_nonneg_left h2.le ha).trans_eq (mul_one a)).trans_lt ha1
  have hiter (N : ℕ) :
      p732S q a = p732P (a * q ^ 2) (q ^ 4) N * p732S q (a * (q ^ 4) ^ N) := by
    induction N with
    | zero => simp [p732P, RNotes.Upstream.finiteQPoch_zero]
    | succ N ih =>
        have haN : 0 ≤ a * (q ^ 4) ^ N := by positivity
        have haN1 : a * (q ^ 4) ^ N < 1 :=
          ((mul_le_mul_of_nonneg_left (pow_le_one₀ (pow_nonneg hq.le 4) h4.le) ha).trans_eq
            (mul_one a)).trans_lt ha1
        rw [ih, p732_S_step q (a * (q ^ 4) ^ N) hq h1 haN haN1,
          p732P_succ]
        rw [show a * (q ^ 4) ^ N * q ^ 4 = a * (q ^ 4) ^ (N + 1) by
          rw [pow_succ]; ring]
        ring
  have ht := (p732_fin_lim (a * q ^ 2) (q ^ 4) ha' ha'1
    (pow_pos hq 4) h4).mul (p732_S_limit q a hq h1 ha ha1)
  have hc : Tendsto (fun _ : ℕ => p732S q a) atTop
      (nhds (p732Inf (a * q ^ 2) (q ^ 4) * p732S q 0)) :=
    ht.congr (fun N => (hiter N).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hc

theorem entry_7_3_2_series_ratio (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    p732F q q (q ^ 2) / (p732F q q (q ^ 2) - q * p732F q q (q ^ 2 * q ^ 2)) =
      p732Inf (q ^ 3) (q ^ 4) / p732Inf q (q ^ 4) := by
  have h2 := p732_disk q hq h1 2 (by decide)
  have h3 := p732_disk q hq h1 3 (by decide)
  have h4 := p732_disk q hq h1 4 (by decide)
  have hs := p732_F_coeff_shift q q (q ^ 2) hq h1 hq.le h1 (sq_nonneg q) h2.le
  rw [show q * q ^ 2 = q ^ 3 by ring] at hs
  rw [hs]
  change p732S q q / ((1 - q) * p732S q (q ^ 3)) = _
  rw [p732_S_eval q q hq h1 hq.le h1,
    p732_S_eval q (q ^ 3) hq h1 (pow_nonneg hq.le _) h3,
    show q * q ^ 2 = q ^ 3 by ring,
    show q ^ 3 * q ^ 2 = q * q ^ 4 by ring]
  rw [p732_inf_head q (q ^ 4) hq.le h1 (pow_pos hq _) h4]
  have hS : 0 < p732S q 0 := by
    unfold p732S
    have h := p732_F_ge_one q 0 (q ^ 2) hq h1 (by norm_num) (by norm_num)
      (sq_nonneg q) h2.le
    linarith
  have hP : 0 < p732Inf (q * q ^ 4) (q ^ 4) := by
    apply p732_inf_pos _ _ (by positivity) _ (pow_pos hq _) h4
    exact ((mul_le_mul_of_nonneg_left h4.le hq.le).trans_eq (mul_one q)).trans_lt h1
  field_simp [ne_of_gt (sub_pos.mpr h1), hS.ne', hP.ne'] <;> ring

-- Forward continuants and convergence via a bounded reciprocal-tail solution.
private def p732den (q : ℝ) (n : ℕ) : ℝ := (q ^ n)⁻¹ + q ^ n

private def p732pair (q : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | 1 => (p732den q 1, p732den q 1 - 1)
  | n + 2 =>
      (p732den q (n + 2) * (p732pair q (n + 1)).1 - (p732pair q n).1,
       p732den q (n + 2) * (p732pair q (n + 1)).2 - (p732pair q n).2)

private lemma p732den_ge_two (q : ℝ) (hq : 0 < q) (n : ℕ) :
    2 ≤ p732den q n := by
  have hp : 0 < q ^ n := pow_pos hq _
  unfold p732den
  rw [show (q ^ n)⁻¹ + q ^ n = (1 + (q ^ n) ^ 2) / q ^ n by
    field_simp [hp.ne'] <;> ring]
  apply (le_div_iff₀ hp).2
  nlinarith [sq_nonneg (q ^ n - 1)]

private lemma p732pair_bounds (q : ℝ) (hq : 0 < q) (n : ℕ) :
    1 ≤ (p732pair q n).2 ∧ (p732pair q n).2 ≤ (p732pair q (n + 1)).2 := by
  induction n with
  | zero =>
      change (1 : ℝ) ≤ 1 ∧ 1 ≤ p732den q 1 - 1
      exact ⟨le_rfl, by linarith [p732den_ge_two q hq 1]⟩
  | succ n ih =>
      refine ⟨ih.1.trans ih.2, ?_⟩
      change (p732pair q (n + 1)).2 ≤
        p732den q (n + 2) * (p732pair q (n + 1)).2 - (p732pair q n).2
      have hpos : 0 ≤ (p732pair q (n + 1)).2 := by linarith [ih.1, ih.2]
      have h := mul_le_mul_of_nonneg_right (p732den_ge_two q hq (n + 2)) hpos
      linarith [ih.2]

private lemma p732pair_bridge (x : ℝ) (n : ℕ) :
    ch07Continuants ch07MinusNumerator (ch07MinusDenominator 4 x) n =
      (((p732pair (Real.exp (-x)) n).1 : ℂ),
       ((p732pair (Real.exp (-x)) n).2 : ℂ)) := by
  let q := Real.exp (-x)
  have hd (k : ℕ) : ch07MinusDenominator 4 x k = (p732den q k : ℂ) := by
    have he : Real.exp ((k : ℝ) * x) = (q ^ k)⁻¹ := by
      dsimp [q]
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      ring
    simp only [ch07MinusDenominator, show ¬ (4 : ℕ) = 3 by decide, if_neg,
      p732den, he, p732_exp_pow x k] <;> rfl
  change ch07Continuants ch07MinusNumerator (ch07MinusDenominator 4 x) n =
    (((p732pair q n).1 : ℂ), ((p732pair q n).2 : ℂ))
  induction n using Nat.strong_induction_on with
  | h n ih =>
      match n with
      | 0 => simp [ch07Continuants, p732pair]
      | 1 => simp [ch07Continuants, p732pair, hd, ch07MinusNumerator, sub_eq_add_neg]
      | m + 2 =>
          rw [ch07Continuants, ih (m + 1) (by omega), ih m (by omega)]
          simp only [hd, ch07MinusNumerator, Prod.fst, Prod.snd, neg_one_mul,
            p732pair, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
            Complex.ofReal_neg, sub_eq_add_neg]

private lemma p732_limit_of_reciprocal (q : ℝ) (hq : 0 < q) (h1 : q < 1)
    (r : ℕ → ℝ) (hr0 : ∀ n, 0 ≤ r n) (hr1 : ∀ n, r n ≤ q)
    (hrec : ∀ n, r n * (p732den q (n + 1) - r (n + 1)) = 1) :
    Tendsto (fun n : ℕ => (p732pair q n).1 / (p732pair q n).2) atTop
      (nhds (1 / (1 - r 0))) := by
  let v : ℝ := 1 / (1 - r 0)
  have hp : 0 < 1 - r 0 := by linarith [hr1 0]
  have hv : 0 < v := one_div_pos.mpr hp
  have hv1 : v - 1 = v * r 0 := by
    dsimp [v]
    field_simp [hp.ne'] <;> ring
  let E : ℕ → ℝ := fun n => v * (p732pair q n).2 - (p732pair q n).1
  have he0 : E 0 = v * r 0 := by
    simpa only [E, p732pair, mul_one] using hv1
  have he (n : ℕ) : E (n + 2) = p732den q (n + 2) * E (n + 1) - E n := by
    change v * (p732den q (n + 2) * (p732pair q (n + 1)).2 - (p732pair q n).2) -
      (p732den q (n + 2) * (p732pair q (n + 1)).1 - (p732pair q n).1) = _
    dsimp [E]
    ring
  have hstep (n : ℕ) : E (n + 1) = E n * r (n + 1) := by
    induction n with
    | zero =>
        simp only [Nat.zero_add, E, p732pair, mul_one]
        have hrec0 : r 0 * (p732den q 1 - r 1) = 1 := by
          simpa only [Nat.zero_add] using hrec 0
        calc
          _ = p732den q 1 * (v - 1) - v := by ring
          _ = v * (r 0 * (p732den q 1 - r 1) - 1) + (v - 1) * r 1 := by
            rw [hv1]; ring
          _ = _ := by rw [hrec0]; ring
    | succ n ih =>
        change E (n + 2) = E (n + 1) * r (n + 2)
        rw [he n, ih]
        linear_combination E n * hrec (n + 1)
  have hE (n : ℕ) : 0 ≤ E n ∧ E n ≤ E 0 * q ^ n := by
    induction n with
    | zero => rw [pow_zero, mul_one, he0]; exact ⟨mul_nonneg hv.le (hr0 0), le_rfl⟩
    | succ n ih =>
        rw [hstep n]
        refine ⟨mul_nonneg ih.1 (hr0 (n + 1)), ?_⟩
        have hnon : 0 ≤ E 0 * q ^ n := ih.1.trans ih.2
        have hmul : E n * r (n + 1) ≤ (E 0 * q ^ n) * q :=
          mul_le_mul ih.2 (hr1 (n + 1)) (hr0 (n + 1)) hnon
        simpa only [pow_succ q n, mul_assoc] using hmul
  have hb (n : ℕ) :
      ‖(p732pair q n).1 / (p732pair q n).2 - v‖ ≤ E 0 * q ^ n := by
    have hQ := (p732pair_bounds q hq n).1
    have hQ0 : 0 < (p732pair q n).2 := by linarith
    rw [show (p732pair q n).1 / (p732pair q n).2 - v =
      -E n / (p732pair q n).2 by
        dsimp [E]
        field_simp [hQ0.ne'] <;> ring]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (hE n).1,
      abs_of_pos hQ0]
    exact (div_le_self (hE n).1 hQ).trans (hE n).2
  have ht : Tendsto (fun n : ℕ => E 0 * q ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le h1).const_mul (E 0)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun n => norm_nonneg _) hb ht)

private lemma p732_cf_ratio (x : ℝ) (hx : 0 < x) :
    ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 4 x)
      ((p732Inf (Real.exp (-x) ^ 3) (Real.exp (-x) ^ 4) /
        p732Inf (Real.exp (-x)) (Real.exp (-x) ^ 4) : ℝ) : ℂ) := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have h1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h2 := p732_disk q hq h1 2 (by decide)
  let U : ℕ → ℝ := fun n => p732F q q ((q ^ 2) ^ n)
  have hu (n : ℕ) : 0 < U n := by
    have h := p732_F_ge_one q q ((q ^ 2) ^ n) hq h1 hq.le h1
      (pow_nonneg (sq_nonneg q) _) (pow_le_one₀ (sq_nonneg q) h2.le)
    change 1 ≤ U n at h
    linarith
  have hm (n : ℕ) : U (n + 1) ≤ U n := by
    apply p732_F_mono q q _ _ hq h1 hq.le h1 (by positivity) _
      (pow_le_one₀ (sq_nonneg q) h2.le)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left h2.le (pow_nonneg (sq_nonneg q) _)).trans_eq
      (mul_one _)
  have hU (n : ℕ) :
      U n = (1 + (q ^ 2) ^ n) * U (n + 1) -
        q * (q ^ 2) ^ n * U (n + 2) := by
    have h := entry_7_3_2_series_recurrence q q ((q ^ 2) ^ n)
      hq h1 hq.le h1 (pow_nonneg (sq_nonneg q) _) (pow_le_one₀ (sq_nonneg q) h2.le)
    simpa only [U, pow_succ' (q ^ 2) (n + 1), pow_succ' (q ^ 2) n] using h
  let r : ℕ → ℝ := fun n => q ^ (n + 1) * U (n + 2) / U (n + 1)
  have hr0 (n : ℕ) : 0 ≤ r n :=
    div_nonneg (mul_nonneg (pow_nonneg hq.le _) (hu _).le) (hu _).le
  have hr1 (n : ℕ) : r n ≤ q := by
    have hp : q ^ (n + 1) ≤ q := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hq.le h1.le) hq.le).trans_eq (mul_one q)
    apply (div_le_iff₀ (hu (n + 1))).2
    exact mul_le_mul hp (hm (n + 1)) (hu _).le hq.le
  have hrec (n : ℕ) : r n * (p732den q (n + 1) - r (n + 1)) = 1 := by
    have hp : (q ^ 2) ^ (n + 1) = (q ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 (n + 1)]
    have hqn : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq.ne'
    have hUn : U (n + 1) = (1 + (q ^ (n + 1)) ^ 2) * U (n + 2) -
        q * (q ^ (n + 1)) ^ 2 * U (n + 3) := by
      simpa only [hp] using hU (n + 1)
    change (q ^ (n + 1) * U (n + 2) / U (n + 1)) *
      ((q ^ (n + 1))⁻¹ + q ^ (n + 1) -
        q ^ (n + 2) * U (n + 3) / U (n + 2)) = 1
    have hqstep : q ^ (n + 2) = q * q ^ (n + 1) := by
      simpa only [Nat.add_assoc] using (pow_succ' q (n + 1))
    rw [hqstep]
    calc
      _ = ((1 + (q ^ (n + 1)) ^ 2) * U (n + 2) -
          q * (q ^ (n + 1)) ^ 2 * U (n + 3)) / U (n + 1) := by
        field_simp [hqn, (hu (n + 1)).ne', (hu (n + 2)).ne'] <;> ring
      _ = 1 := by rw [← hUn, div_self (hu (n + 1)).ne']
  have hv : 1 / (1 - r 0) = p732Inf (q ^ 3) (q ^ 4) / p732Inf q (q ^ 4) := by
    have hp : 0 < 1 - r 0 := by linarith [hr1 0]
    have he : 1 - r 0 = (U 1 - q * U 2) / U 1 := by
      dsimp [r]
      simp only [zero_add, pow_one]
      field_simp [(hu 1).ne'] <;> ring
    rw [he]
    have hratio := entry_7_3_2_series_ratio q hq h1
    change 1 / ((p732F q q ((q ^ 2) ^ 1) - q * p732F q q ((q ^ 2) ^ 2)) /
      p732F q q ((q ^ 2) ^ 1)) = _
    simpa only [pow_one, pow_two, one_div, inv_div] using hratio
  have ht := p732_limit_of_reciprocal q hq h1 r hr0 hr1 hrec
  rw [hv] at ht
  refine ⟨Eventually.of_forall (fun n => ?_), ?_⟩
  · rw [p732pair_bridge]
    change (((p732pair q n).2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt (show 0 < (p732pair q n).2 by
      linarith [(p732pair_bounds q hq n).1]))
  · change Tendsto (ch07Convergent ch07MinusNumerator (ch07MinusDenominator 4 x)) atTop
      (nhds ((p732Inf (q ^ 3) (q ^ 4) / p732Inf q (q ^ 4) : ℝ) : ℂ))
    have htC := (Complex.continuous_ofReal.tendsto _).comp ht
    apply htC.congr
    intro n
    rw [ch07Convergent, p732pair_bridge]
    change (((p732pair q n).1 / (p732pair q n).2 : ℝ) : ℂ) =
      ((p732pair q n).1 : ℂ) / ((p732pair q n).2 : ℂ)
    exact Complex.ofReal_div _ _

private lemma p732_Icc : Finset.Icc (1 : ℕ) (4 - 1) = {1,2,3} := by decide

private lemma p732_product_ratio (x : ℝ) :
    ch07Product 4 ch07Chi4 x = ch07Poch 4 3 x / ch07Poch 4 1 x := by
  have h1 : ch07Chi4 1 = 1 := by norm_num [ch07Chi4]
  have h2 : ch07Chi4 2 = 0 := by norm_num [ch07Chi4]
  have h3 : ch07Chi4 3 = -1 := by norm_num [ch07Chi4]
  unfold ch07Product
  rw [p732_Icc, Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2,3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.prod_singleton, h1, h2, h3, neg_zero, neg_neg]
  change (ch07Poch 4 1 x) ^ (-1 : ℝ) *
    ((ch07Poch 4 2 x) ^ (0 : ℝ) * (ch07Poch 4 3 x) ^ (1 : ℝ)) =
      ch07Poch 4 3 x / ch07Poch 4 1 x
  rw [Real.rpow_neg_one, Real.rpow_zero, Real.rpow_one, one_mul, div_eq_mul_inv, mul_comm]

private lemma p732_moment : ch07Moment 4 ch07Chi4 1 = -2 := by
  unfold ch07Moment
  rw [p732_Icc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  norm_num [ch07Chi4]

private lemma p732_gamma_sum :
    (∑ r ∈ Finset.Icc 1 (4 - 1), ch07Chi4 r * Real.log (Real.Gamma ((r : ℝ) / 4))) =
      Real.log (Real.Gamma (1 / 4 : ℝ)) - Real.log (Real.Gamma (3 / 4 : ℝ)) := by
  rw [p732_Icc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2,3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  norm_num [ch07Chi4] <;> ring

private lemma p732_oddG_eq (x : ℝ) :
    ch07OddG 4 ch07Chi4 x =
      Real.log (ch07Product 4 ch07Chi4 x) + Real.log (4 * x) / 2 -
        (Real.log (Real.Gamma (1 / 4 : ℝ)) - Real.log (Real.Gamma (3 / 4 : ℝ))) := by
  unfold ch07OddG
  rw [p732_moment]
  norm_num only [Nat.cast_ofNat]
  rw [p732_gamma_sum]
  ring

private lemma p732_normalized_product (x : ℝ) (hx : 0 < x) :
    (Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ)) *
      Real.exp (ch07OddG 4 ch07Chi4 x) / (2 * Real.sqrt x) =
      ch07Product 4 ch07Chi4 x := by
  have hA : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hB : 0 < Real.Gamma (3 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hz : 0 < 4 * x := by positivity
  have hc := entry_7_3_2_poch_converges x hx
  have hP : 0 < ch07Product 4 ch07Chi4 x := by
    rw [p732_product_ratio]
    exact div_pos (hc 3 (by decide)).2 (hc 1 (by decide)).2
  have he : Real.exp (Real.log (4 * x) / 2) = 2 * Real.sqrt x := by
    calc
      _ = Real.sqrt (4 * x) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz]
        congr 1
        ring
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) x]; norm_num
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  rw [p732_oddG_eq, Real.exp_sub, Real.exp_add, Real.exp_log hP, he,
    ← Real.log_div hA.ne' hB.ne', Real.exp_log (div_pos hA hB)]
  field_simp [hA.ne', hB.ne', hs.ne'] <;> ring

theorem entry_7_3_2_first_conjunct (x : ℝ) (hx : 0 < x) :
    ch07PochConverges 4 x ∧
      ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 4 x)
        (((Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ)) *
          Real.exp (ch07OddG 4 ch07Chi4 x) / (2 * Real.sqrt x) : ℝ) : ℂ) := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have h1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h3 := p732_disk q hq h1 3 (by decide)
  have h4 := p732_disk q hq h1 4 (by decide)
  have hP (r : ℕ) (hr : r ≠ 0) : ch07Poch 4 r x = p732Inf (q ^ r) (q ^ 4) := by
    unfold ch07Poch
    rw [p732_exp_pow x r, p732_exp_pow x 4]
    exact p732_poch_bridge _ _ (pow_nonneg hq.le _) (p732_disk q hq h1 r hr)
      (pow_pos hq _) h4
  refine ⟨entry_7_3_2_poch_converges x hx, ?_⟩
  rw [p732_normalized_product x hx, p732_product_ratio, hP 3 (by decide),
    hP 1 (by decide), pow_one]
  exact p732_cf_ratio x hx

end


-- Logarithmic half of the proof: exact Lambert series and the constant
-- term. The constant is obtained by finite-product squeezing, not by
-- assuming a q-gamma theorem.
noncomputable section

open Set

private lemma p732_log_inf_lambert (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    Summable (fun m : ℕ => a ^ (m + 1) / ((m : ℝ) + 1) /
      (1 - b ^ (m + 1))) ∧
    -Real.log (p732Inf a b) =
      ∑' m : ℕ, a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1)) := by
  let f : ℕ → ℕ → ℝ := fun j m =>
    (a * b ^ j) ^ (m + 1) / ((m : ℝ) + 1)
  have hrow (j : ℕ) : HasSum (f j) (-Real.log (1 - a * b ^ j)) := by
    have hp : 0 < a * b ^ j := mul_pos ha (pow_pos hb j)
    have hlt : a * b ^ j < 1 := by
      linarith only [p732_factor_pos a b ha.le ha1 hb hb1 j]
    have habs : |a * b ^ j| < 1 := by rw [abs_of_pos hp]; exact hlt
    simpa only [f] using Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hf0 : ∀ p : ℕ × ℕ, 0 ≤ Function.uncurry f p := by
    rintro ⟨j,m⟩
    dsimp [Function.uncurry,f]
    positivity
  have hf : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg hf0).2
    refine ⟨fun j => (hrow j).summable, ?_⟩
    have hlog := (p732_prod_log a b ha.le ha1 hb hb1).1.neg
    exact hlog.congr (fun j => (hrow j).tsum_eq.symm)
  have hcol (m : ℕ) : HasSum (fun j => f j m)
      (a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
    have hbpow : b ^ (m + 1) < 1 :=
      pow_lt_one₀ hb.le hb1 (by omega : m + 1 ≠ 0)
    have hgeom := (hasSum_geometric_of_lt_one (pow_nonneg hb.le (m + 1))
      hbpow).mul_left (a ^ (m + 1) / ((m : ℝ) + 1))
    have hs : HasSum
        (fun j : ℕ => (a ^ (m + 1) / ((m : ℝ) + 1)) * (b ^ (m + 1)) ^ j)
        (a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) := by
      simpa only [div_eq_mul_inv] using hgeom
    refine hs.congr_fun ?_
    intro j
    dsimp [f]
    have he : (b ^ j) ^ (m + 1) = (b ^ (m + 1)) ^ j := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm j (m + 1)]
    rw [mul_pow, he]
    ring
  have hf' : Summable (fun p : ℕ × ℕ => f p.2 p.1) := hf.prod_symm
  have hcols : Summable (fun m : ℕ =>
      a ^ (m + 1) / ((m : ℝ) + 1) / (1 - b ^ (m + 1))) :=
    (hf'.hasSum.prod_fiberwise hcol).summable
  refine ⟨hcols, ?_⟩
  calc
    -Real.log (p732Inf a b) =
        -(∑' j : ℕ, Real.log (1 - a * b ^ j)) := by
      unfold p732Inf
      rw [(p732_prod_log a b ha.le ha1 hb hb1).2.tprod_eq, Real.log_exp]
    _ = ∑' j : ℕ, -Real.log (1 - a * b ^ j) := by rw [tsum_neg]
    _ = ∑' j : ℕ, ∑' m : ℕ, f j m :=
      tsum_congr (fun j => (hrow j).tsum_eq.symm)
    _ = ∑' m : ℕ, ∑' j : ℕ, f j m := hf.tsum_comm.symm
    _ = _ := tsum_congr (fun m => (hcol m).tsum_eq)

private lemma p732_kernel_algebra (t d : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hd : 0 < d) :
    t / d / (1 - t ^ 4) - t ^ 3 / d / (1 - t ^ 4) =
      (t / (1 + t ^ 2)) / d := by
  have h4 : 1 - t ^ 4 ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ ht.le ht1 (by decide : (4 : ℕ) ≠ 0))).ne'
  have h2 : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp [h4,h2,hd.ne'] <;> ring

-- A shifted tail is the same Lambert kernel multiplied by w^(m+1).
-- w=1 gives the full product, w=q^(4M) gives the tail after M factors.
private lemma p732_tail_lambert (q w : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    Summable (fun m : ℕ => w ^ (m + 1) *
      (q ^ (m + 1) / (1 + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1)) ∧
    Real.log (p732Inf (q ^ 3 * w) (q ^ 4)) -
      Real.log (p732Inf (q * w) (q ^ 4)) =
        ∑' m : ℕ, w ^ (m + 1) *
          (q ^ (m + 1) / (1 + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1) := by
  have h3 := p732_disk q hq hq1 3 (by decide)
  have h4 := p732_disk q hq hq1 4 (by decide)
  have hqw : q * w < 1 :=
    (mul_le_of_le_one_right hq.le hw1).trans_lt hq1
  have hq3w : q ^ 3 * w < 1 :=
    (mul_le_of_le_one_right (pow_nonneg hq.le 3) hw1).trans_lt h3
  have hL := p732_log_inf_lambert (q * w) (q ^ 4)
    (mul_pos hq hw) hqw (pow_pos hq 4) h4
  have hR := p732_log_inf_lambert (q ^ 3 * w) (q ^ 4)
    (mul_pos (pow_pos hq 3) hw) hq3w (pow_pos hq 4) h4
  let f : ℕ → ℝ := fun m =>
    (q * w) ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 4) ^ (m + 1)) -
      (q ^ 3 * w) ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ 4) ^ (m + 1))
  have hf (m : ℕ) : f m = w ^ (m + 1) *
      (q ^ (m + 1) / (1 + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1) := by
    have he3 : (q ^ 3) ^ (m + 1) = (q ^ (m + 1)) ^ 3 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 (m + 1)]
    have he4 : (q ^ 4) ^ (m + 1) = (q ^ (m + 1)) ^ 4 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 4 (m + 1)]
    dsimp [f]
    rw [mul_pow, mul_pow, he3, he4]
    calc
      _ = w ^ (m + 1) *
          (q ^ (m + 1) / ((m : ℝ) + 1) / (1 - (q ^ (m + 1)) ^ 4) -
            (q ^ (m + 1)) ^ 3 / ((m : ℝ) + 1) / (1 - (q ^ (m + 1)) ^ 4)) := by ring
      _ = _ := by
        rw [p732_kernel_algebra _ _ (pow_pos hq _) (pow_lt_one₀ hq.le hq1
          (by omega : m + 1 ≠ 0)) (by positivity)]
        ring
  have hs : Summable f := hL.1.sub hR.1
  refine ⟨hs.congr hf, ?_⟩
  calc
    _ = (∑' m : ℕ, (q * w) ^ (m + 1) / ((m : ℝ) + 1) /
        (1 - (q ^ 4) ^ (m + 1))) -
      (∑' m : ℕ, (q ^ 3 * w) ^ (m + 1) / ((m : ℝ) + 1) /
        (1 - (q ^ 4) ^ (m + 1))) := by
      linarith only [hL.2,hR.2]
    _ = ∑' m : ℕ, f m := (hL.1.tsum_sub hR.1).symm
    _ = _ := tsum_congr hf

private lemma p732_product_at_exp (x : ℝ) (hx : 0 < x) :
    ch07Product 4 ch07Chi4 x =
      p732Inf (Real.exp (-x) ^ 3) (Real.exp (-x) ^ 4) /
        p732Inf (Real.exp (-x)) (Real.exp (-x) ^ 4) := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have h1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h4 := p732_disk q hq h1 4 (by decide)
  have hP (r : ℕ) (hr : r ≠ 0) : ch07Poch 4 r x = p732Inf (q ^ r) (q ^ 4) := by
    unfold ch07Poch
    rw [p732_exp_pow x r, p732_exp_pow x 4]
    exact p732_poch_bridge _ _ (pow_nonneg hq.le _) (p732_disk q hq h1 r hr)
      (pow_pos hq _) h4
  rw [p732_product_ratio, hP 3 (by decide), hP 1 (by decide), pow_one]

private lemma p732_exp_index (x : ℝ) (m : ℕ) :
    Real.exp (-(((m : ℝ) + 1) * x)) = Real.exp (-x) ^ (m + 1) := by
  rw [← p732_exp_pow x (m + 1)]
  congr 1 <;> push_cast <;> ring

/-- The even kernel 1/(2 cosh t), written as an exponential quotient. -/
def entry732Kernel (t : ℝ) : ℝ :=
  Real.exp (-t) / (1 + Real.exp (-t) ^ 2)

theorem entry_7_3_2_log_lambert (x : ℝ) (hx : 0 < x) :
    Summable (fun m : ℕ => entry732Kernel (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)) ∧
    Real.log (ch07Product 4 ch07Chi4 x) =
      ∑' m : ℕ, entry732Kernel (((m : ℝ) + 1) * x) / ((m : ℝ) + 1) := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have h1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h4 := p732_disk q hq h1 4 (by decide)
  have h3 := p732_disk q hq h1 3 (by decide)
  have hp1 := p732_inf_pos q (q ^ 4) hq.le h1 (pow_pos hq _) h4
  have hp3 := p732_inf_pos (q ^ 3) (q ^ 4) (pow_nonneg hq.le _) h3 (pow_pos hq _) h4
  have h := p732_tail_lambert q 1 hq h1 zero_lt_one le_rfl
  rw [p732_product_at_exp x hx, Real.log_div hp3.ne' hp1.ne']
  simpa only [q, entry732Kernel, p732_exp_index, mul_one, one_pow, one_mul] using h

theorem entry_7_3_2_oddG_lambert (x : ℝ) (hx : 0 < x) :
    ch07OddG 4 ch07Chi4 x =
      (∑' m : ℕ, entry732Kernel (((m : ℝ) + 1) * x) / ((m : ℝ) + 1)) +
        Real.log (4 * x) / 2 -
        (Real.log (Real.Gamma (1 / 4 : ℝ)) - Real.log (Real.Gamma (3 / 4 : ℝ))) := by
  rw [p732_oddG_eq, (entry_7_3_2_log_lambert x hx).2]

-- For t in (0,1), t/2 <= t/(1+t^2) <= 1/2.
-- Therefore the shifted Lambert series is between two log series.
private lemma p732_tail_bounds (q w : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) (hw1 : w < 1) :
    -Real.log (1 - q * w) / 2 ≤
      Real.log (p732Inf (q ^ 3 * w) (q ^ 4)) - Real.log (p732Inf (q * w) (q ^ 4)) ∧
    Real.log (p732Inf (q ^ 3 * w) (q ^ 4)) - Real.log (p732Inf (q * w) (q ^ 4)) ≤
      -Real.log (1 - w) / 2 := by
  have h := p732_tail_lambert q w hq hq1 hw hw1.le
  have hqw : |q * w| < 1 := by
    rw [abs_of_pos (mul_pos hq hw)]
    exact (mul_le_of_le_one_right hq.le hw1.le).trans_lt hq1
  have habs : |w| < 1 := by rwa [abs_of_pos hw]
  have hsL := (Real.hasSum_pow_div_log_of_abs_lt_one hqw).div_const (2 : ℝ)
  have hsU := (Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const (2 : ℝ)
  have hb (m : ℕ) :
      (q * w) ^ (m + 1) / ((m : ℝ) + 1) / 2 ≤
        w ^ (m + 1) * (q ^ (m + 1) / (1 + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1) ∧
      w ^ (m + 1) * (q ^ (m + 1) / (1 + (q ^ (m + 1)) ^ 2)) / ((m : ℝ) + 1) ≤
        w ^ (m + 1) / ((m : ℝ) + 1) / 2 := by
    let t := q ^ (m + 1)
    have ht : 0 < t := pow_pos hq _
    have ht1 : t ≤ 1 := pow_le_one₀ hq.le hq1.le
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
    have hd : 0 < (m : ℝ) + 1 := by positivity
    have hlow : t / 2 ≤ t / (1 + t ^ 2) :=
      div_le_div_of_nonneg_left ht.le (by positivity) (by linarith only [ht2])
    have hupp : t / (1 + t ^ 2) ≤ 1 / 2 := by
      apply (div_le_div_iff₀ (by positivity : 0 < 1 + t ^ 2) (by norm_num : (0 : ℝ) < 2)).2
      nlinarith [sq_nonneg (t - 1)]
    change (q * w) ^ (m + 1) / ((m : ℝ) + 1) / 2 ≤
      w ^ (m + 1) * (t / (1 + t ^ 2)) / ((m : ℝ) + 1) ∧
      w ^ (m + 1) * (t / (1 + t ^ 2)) / ((m : ℝ) + 1) ≤
      w ^ (m + 1) / ((m : ℝ) + 1) / 2
    constructor
    · calc
        _ = w ^ (m + 1) * (t / 2) / ((m : ℝ) + 1) := by
          rw [mul_pow]; dsimp [t]; ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlow (pow_nonneg hw.le _)) hd.le
    · calc
        _ ≤ w ^ (m + 1) * (1 / 2) / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hupp (pow_nonneg hw.le _)) hd.le
        _ = _ := by ring
  have hL := hsL.summable.tsum_le_tsum (fun m => (hb m).1) h.1
  have hU := h.1.tsum_le_tsum (fun m => (hb m).2) hsU.summable
  rw [hsL.tsum_eq, ← h.2] at hL
  rw [hsU.tsum_eq, ← h.2] at hU
  exact ⟨hL,hU⟩

private lemma p732_log_split (a b : ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) (N : ℕ) :
    Real.log (p732Inf a b) =
      (∑ j ∈ Finset.range N, Real.log (1 - a * b ^ j)) +
        Real.log (p732Inf (a * b ^ N) b) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have ha' : 0 ≤ a * b ^ n := by positivity
    have ha'1 : a * b ^ n < 1 :=
      (mul_le_of_le_one_right ha (pow_le_one₀ hb.le hb1.le)).trans_lt ha1
    have hn0 : 0 ≤ a * b ^ (n + 1) := by positivity
    have hn1 : a * b ^ (n + 1) < 1 :=
      (mul_le_of_le_one_right ha (pow_le_one₀ hb.le hb1.le)).trans_lt ha1
    have he := p732_inf_head (a * b ^ n) b ha' ha'1 hb hb1
    rw [show a * b ^ n * b = a * b ^ (n + 1) by rw [pow_succ]; ring] at he
    rw [ih, Finset.sum_range_succ, he,
      Real.log_mul (p732_factor_pos a b ha ha1 hb hb1 n).ne'
        (p732_inf_pos _ _ hn0 hn1 hb hb1).ne']
    ring

private def p732Prefix (q : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (Real.log (1 - q ^ 3 * (q ^ 4) ^ j) -
    Real.log (1 - q * (q ^ 4) ^ j))

private lemma p732_log_ratio_split (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (N : ℕ) :
    Real.log (p732Inf (q ^ 3) (q ^ 4) / p732Inf q (q ^ 4)) =
      p732Prefix q N +
        (Real.log (p732Inf (q ^ 3 * (q ^ 4) ^ N) (q ^ 4)) -
          Real.log (p732Inf (q * (q ^ 4) ^ N) (q ^ 4))) := by
  have h3 := p732_disk q hq hq1 3 (by decide)
  have h4 := p732_disk q hq hq1 4 (by decide)
  have hp1 := p732_inf_pos q (q ^ 4) hq.le hq1 (pow_pos hq _) h4
  have hp3 := p732_inf_pos (q ^ 3) (q ^ 4) (pow_nonneg hq.le _) h3 (pow_pos hq _) h4
  rw [Real.log_div hp3.ne' hp1.ne',
    p732_log_split (q ^ 3) (q ^ 4) (pow_nonneg hq.le _) h3 (pow_pos hq _) h4 N,
    p732_log_split q (q ^ 4) hq.le hq1 (pow_pos hq _) h4 N]
  unfold p732Prefix
  rw [Finset.sum_sub_distrib]
  ring

private lemma p732_shift_exp (x : ℝ) (r n : ℕ) :
    Real.exp (-x) ^ r * (Real.exp (-x) ^ 4) ^ n =
      Real.exp (-((r : ℝ) + 4 * (n : ℝ)) * x) := by
  rw [← pow_mul, ← pow_add, ← p732_exp_pow x (r + 4 * n)]
  congr 1
  push_cast
  ring

private def p732GammaDiff : ℝ :=
  Real.log (Real.Gamma (1 / 4 : ℝ)) - Real.log (Real.Gamma (3 / 4 : ℝ))

private def p732Bracket (r : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  p732Prefix (Real.exp (-x)) (N + 1) +
    (Real.log (4 * x) -
      Real.log (1 - Real.exp (-(4 * ((N : ℝ) + 1) + r) * x))) / 2 -
    p732GammaDiff

private lemma p732_bracket (N : ℕ) (x : ℝ) (hx : 0 < x) :
    p732Bracket 1 N x ≤ ch07OddG 4 ch07Chi4 x ∧
      ch07OddG 4 ch07Chi4 x ≤ p732Bracket 0 N x := by
  let q := Real.exp (-x)
  let w := (q ^ 4) ^ (N + 1)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have h4 := p732_disk q hq hq1 4 (by decide)
  have hw : 0 < w := pow_pos (pow_pos hq 4) _
  have hw1 : w < 1 := pow_lt_one₀ (pow_nonneg hq.le 4) h4 (by omega)
  have hb := p732_tail_bounds q w hq hq1 hw hw1
  have hEw : w = Real.exp (-(4 * ((N : ℝ) + 1) + 0) * x) := by
    have he := p732_shift_exp x 0 (N + 1)
    simpa only [q,w,pow_zero,one_mul,Nat.cast_zero,Nat.cast_add,Nat.cast_one,
      zero_add,add_zero] using he
  have hEqw : q * w = Real.exp (-(4 * ((N : ℝ) + 1) + 1) * x) := by
    have he := p732_shift_exp x 1 (N + 1)
    simp only [pow_one,Nat.cast_one,Nat.cast_add] at he
    change Real.exp (-x) * (Real.exp (-x) ^ 4) ^ (N + 1) = _
    rw [he]
    congr 1
    ring
  rw [p732_oddG_eq, p732_product_at_exp x hx, p732_log_ratio_split q hq hq1 (N + 1)]
  unfold p732Bracket p732GammaDiff
  rw [← hEqw, ← hEw]
  dsimp only [q, w] at hb ⊢
  constructor
  · linarith only [hb.1]
  · linarith only [hb.2]

-- Each fixed finite bracket has an ordinary right limit as x tends to 0.
private lemma p732_gap_limit (c : ℝ) :
    Tendsto (fun x : ℝ => (1 - Real.exp (-c * x)) / x)
      (nhdsWithin 0 (Ioi 0)) (nhds c) := by
  have hlin : HasDerivAt (fun x : ℝ => -c * x) (-c) 0 := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-c)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-c * x)) (-c) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-c * (0 : ℝ))).comp 0 hlin
  have hgap : HasDerivAt (fun x : ℝ => 1 - Real.exp (-c * x)) c 0 := by
    simpa using hexp.const_sub (1 : ℝ)
  simpa only [zero_add,mul_zero,Real.exp_zero,sub_self,sub_zero,smul_eq_mul,
    div_eq_mul_inv,mul_comm] using hgap.tendsto_slope_zero_right

private lemma p732_gap_pos (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    0 < 1 - Real.exp (-c * x) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hx))

private lemma p732_log_gap_ratio (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun x : ℝ => Real.log (1 - Real.exp (-c * x)) -
      Real.log (1 - Real.exp (-d * x)))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.log c - Real.log d)) := by
  have hC := (Real.continuousAt_log hc.ne').tendsto.comp (p732_gap_limit c)
  have hD := (Real.continuousAt_log hd.ne').tendsto.comp (p732_gap_limit d)
  apply (hC.sub hD).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  change Real.log ((1 - Real.exp (-c * x)) / x) -
    Real.log ((1 - Real.exp (-d * x)) / x) = _
  rw [Real.log_div (p732_gap_pos c x hc hx').ne' hx'.ne',
    Real.log_div (p732_gap_pos d x hd hx').ne' hx'.ne']
  ring

private lemma p732_log_scale_gap (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (Real.log (4 * x) -
      Real.log (1 - Real.exp (-c * x))) / 2)
      (nhdsWithin 0 (Ioi 0)) (nhds ((Real.log 4 - Real.log c) / 2)) := by
  have hC := (Real.continuousAt_log hc.ne').tendsto.comp (p732_gap_limit c)
  have h4 : Tendsto (fun _ : ℝ => Real.log 4) (nhdsWithin 0 (Ioi 0))
      (nhds (Real.log 4)) := tendsto_const_nhds
  apply ((h4.sub hC).div_const 2).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  change (Real.log 4 - Real.log ((1 - Real.exp (-c * x)) / x)) / 2 =
    (Real.log (4 * x) - Real.log (1 - Real.exp (-c * x))) / 2
  rw [Real.log_div (p732_gap_pos c x hc hx').ne' hx'.ne',
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx'.ne']
  ring

private def p732PrefixLim (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (Real.log (3 + 4 * (j : ℝ)) -
    Real.log (1 + 4 * (j : ℝ)))

private lemma p732_prefix_limit (N : ℕ) :
    Tendsto (fun x : ℝ => p732Prefix (Real.exp (-x)) N)
      (nhdsWithin 0 (Ioi 0)) (nhds (p732PrefixLim N)) := by
  unfold p732Prefix p732PrefixLim
  apply tendsto_finsetSum
  intro j hj
  have h := p732_log_gap_ratio (3 + 4 * (j : ℝ)) (1 + 4 * (j : ℝ))
    (by positivity) (by positivity)
  apply h.congr'
  filter_upwards with x
  have he : Real.exp (-x) * (Real.exp (-x) ^ 4) ^ j =
      Real.exp (-(1 + 4 * (j : ℝ)) * x) := by
    simpa only [pow_one,Nat.cast_one] using p732_shift_exp x 1 j
  rw [p732_shift_exp x 3 j, he]
  norm_num

private def p732BracketLim (r : ℝ) (N : ℕ) : ℝ :=
  p732PrefixLim (N + 1) +
    (Real.log 4 - Real.log (4 * ((N : ℝ) + 1) + r)) / 2 -
    p732GammaDiff

private lemma p732_bracket_limit (r : ℝ) (hr : 0 ≤ r) (N : ℕ) :
    Tendsto (p732Bracket r N) (nhdsWithin 0 (Ioi 0))
      (nhds (p732BracketLim r N)) := by
  unfold p732Bracket p732BracketLim
  exact ((p732_prefix_limit (N + 1)).add
    (p732_log_scale_gap _ (by positivity))).sub tendsto_const_nhds

-- Exact identification of the finite logarithmic bounds with the
-- Bohr--Mollerup approximants, whose limit is in Mathlib.
private lemma p732_prefixLim_gamma (N : ℕ) :
    p732PrefixLim (N + 1) =
      Real.BohrMollerup.logGammaSeq (1 / 4 : ℝ) N -
        Real.BohrMollerup.logGammaSeq (3 / 4 : ℝ) N + Real.log (N : ℝ) / 2 := by
  have he : p732PrefixLim (N + 1) =
      ∑ j ∈ Finset.range (N + 1),
        (Real.log (3 / 4 + (j : ℝ)) - Real.log (1 / 4 + (j : ℝ))) := by
    unfold p732PrefixLim
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (3 : ℝ) + 4 * (j : ℝ) = 4 * (3 / 4 + (j : ℝ)) by ring,
      show (1 : ℝ) + 4 * (j : ℝ) = 4 * (1 / 4 + (j : ℝ)) by ring,
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity),
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity)]
    ring
  rw [he, Finset.sum_sub_distrib]
  unfold Real.BohrMollerup.logGammaSeq
  ring

private lemma p732_bracketLim_atTop (r : ℝ) (hr : 0 ≤ r) :
    Tendsto (p732BracketLim r) atTop (nhds 0) := by
  have hA := Real.BohrMollerup.tendsto_log_gamma (by norm_num : (0 : ℝ) < 1 / 4)
  have hB := Real.BohrMollerup.tendsto_log_gamma (by norm_num : (0 : ℝ) < 3 / 4)
  have hg : Tendsto (fun N : ℕ =>
      Real.BohrMollerup.logGammaSeq (1 / 4 : ℝ) N -
        Real.BohrMollerup.logGammaSeq (3 / 4 : ℝ) N - p732GammaDiff) atTop (nhds 0) := by
    have hc : Tendsto (fun _ : ℕ => p732GammaDiff) atTop (nhds p732GammaDiff) :=
      tendsto_const_nhds
    simpa only [p732GammaDiff,sub_self] using ((hA.sub hB).sub hc)
  have hlog : Tendsto (fun N : ℕ =>
      Real.log ((N : ℝ) + (1 + r / 4)) - Real.log (N : ℝ)) atTop (nhds 0) :=
    (Real.tendsto_log_comp_add_sub_log (1 + r / 4)).comp tendsto_natCast_atTop_atTop
  have h := hg.sub (hlog.div_const 2)
  have hz : Tendsto (fun N : ℕ =>
      (Real.BohrMollerup.logGammaSeq (1 / 4 : ℝ) N -
        Real.BohrMollerup.logGammaSeq (3 / 4 : ℝ) N - p732GammaDiff) -
          (Real.log ((N : ℝ) + (1 + r / 4)) - Real.log (N : ℝ)) / 2)
      atTop (nhds 0) := by
    simpa only [zero_div,sub_zero] using h
  apply hz.congr'
  filter_upwards with N
  unfold p732BracketLim
  rw [p732_prefixLim_gamma,
    show 4 * ((N : ℝ) + 1) + r = 4 * ((N : ℝ) + (1 + r / 4)) by ring,
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity)]
  ring

/-- The normalized correction has zero right limit. This is the
constant-term condition needed when integrating an asymptotic for G'. -/
theorem entry_7_3_2_oddG_tendsto_zero :
    Tendsto (ch07OddG 4 ch07Chi4) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  have hL := (Metric.tendsto_nhds.mp (p732_bracketLim_atTop 1 (by norm_num)))
    (ε / 2) hhalf
  have hU := (Metric.tendsto_nhds.mp (p732_bracketLim_atTop 0 (by norm_num)))
    (ε / 2) hhalf
  obtain ⟨N, hNl, hNu⟩ := (hL.and hU).exists
  have hxl := (Metric.tendsto_nhds.mp (p732_bracket_limit 1 (by norm_num) N))
    (ε / 2) hhalf
  have hxu := (Metric.tendsto_nhds.mp (p732_bracket_limit 0 (by norm_num) N))
    (ε / 2) hhalf
  have hNla : |p732BracketLim 1 N| < ε / 2 := by
    simpa only [Real.dist_eq,sub_zero] using hNl
  have hNua : |p732BracketLim 0 N| < ε / 2 := by
    simpa only [Real.dist_eq,sub_zero] using hNu
  filter_upwards [hxl,hxu,self_mem_nhdsWithin] with x hl hu hx
  have hx' : 0 < x := hx
  have hb := p732_bracket N x hx'
  have hla : |p732Bracket 1 N x - p732BracketLim 1 N| < ε / 2 := by
    simpa only [Real.dist_eq] using hl
  have hua : |p732Bracket 0 N x - p732BracketLim 0 N| < ε / 2 := by
    simpa only [Real.dist_eq] using hu
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · linarith only [(abs_lt.mp hNla).1,(abs_lt.mp hla).1,hb.1]
  · linarith only [(abs_lt.mp hNua).2,(abs_lt.mp hua).2,hb.2]

-- Exact derivative and a locally uniform, summable bound on the
-- derivatives of the Lambert summands.
def entry732KernelSlope (t : ℝ) : ℝ :=
  -(Real.exp (-t) * (1 - Real.exp (-t) ^ 2)) /
    (1 + Real.exp (-t) ^ 2) ^ 2

private lemma p732_kernel_hasDerivAt (t : ℝ) :
    HasDerivAt entry732Kernel (entry732KernelSlope t) t := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def, mul_neg] using
      (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
  have hd := (he.pow 2).const_add (1 : ℝ)
  have hh := he.div hd (by positivity : 1 + Real.exp (-t) ^ 2 ≠ 0)
  convert hh using 1 <;> try rfl
  unfold entry732KernelSlope
  simp only [Pi.pow_apply] <;> ring

private lemma p732_kernelSlope_bound (t : ℝ) (ht : 0 ≤ t) :
    ‖entry732KernelSlope t‖ ≤ Real.exp (-t) := by
  let a := Real.exp (-t)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
  have hn : 0 ≤ a * (1 - a ^ 2) := mul_nonneg ha.le (sub_nonneg.mpr ha2)
  have hd : 1 ≤ (1 + a ^ 2) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
  change ‖-(a * (1 - a ^ 2)) / (1 + a ^ 2) ^ 2‖ ≤ a
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hn,
    abs_of_nonneg (sq_nonneg (1 + a ^ 2))]
  exact (div_le_self hn hd).trans
    (mul_le_of_le_one_right ha.le (by linarith [sq_nonneg a]))

private lemma p732_log_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log (ch07Product 4 ch07Chi4 y))
      (∑' m : ℕ, entry732KernelSlope (((m : ℝ) + 1) * x)) x := by
  let u : ℕ → ℝ := fun m => Real.exp (-(x / 2)) ^ (m + 1)
  have hu : Summable u :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith)))
  have hd (m : ℕ) (y : ℝ) :
      HasDerivAt (fun z : ℝ => entry732Kernel (((m : ℝ) + 1) * z) / ((m : ℝ) + 1))
        (entry732KernelSlope (((m : ℝ) + 1) * y)) y := by
    have hm : HasDerivAt (fun z : ℝ => ((m : ℝ) + 1) * z) ((m : ℝ) + 1) y := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id y).const_mul ((m : ℝ) + 1)
    have h := ((p732_kernel_hasDerivAt (((m : ℝ) + 1) * y)).comp y hm).div_const
      ((m : ℝ) + 1)
    convert h using 1 <;> try rfl
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity] <;> ring
  have hb (m : ℕ) (y : ℝ) (hy : y ∈ Ioi (x / 2)) :
      ‖entry732KernelSlope (((m : ℝ) + 1) * y)‖ ≤ u m := by
    have hy' : x / 2 < y := hy
    have hy0 : 0 < y := by linarith
    have hm : 0 < (m : ℝ) + 1 := by positivity
    calc
      _ ≤ Real.exp (-(((m : ℝ) + 1) * y)) :=
        p732_kernelSlope_bound _ (mul_nonneg hm.le hy0.le)
      _ ≤ Real.exp (-(((m : ℝ) + 1) * (x / 2))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hy'.le hm.le))
      _ = u m := p732_exp_index (x / 2) m
  have hx' : x ∈ Ioi (x / 2) := by change x / 2 < x; linarith
  have h : HasDerivAt
      (fun y : ℝ => ∑' m : ℕ, entry732Kernel (((m : ℝ) + 1) * y) / ((m : ℝ) + 1))
      (∑' m : ℕ, entry732KernelSlope (((m : ℝ) + 1) * x)) x :=
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi (x / 2)).isPreconnected
      (fun m y _ => hd m y) hb hx' (entry_7_3_2_log_lambert x hx).1 hx'
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (entry_7_3_2_log_lambert y (show 0 < y from hy)).2

theorem entry_7_3_2_oddG_hasDerivAt (x : ℝ) (hx : 0 < x) :
    HasDerivAt (ch07OddG 4 ch07Chi4)
      ((∑' m : ℕ, entry732KernelSlope (((m : ℝ) + 1) * x)) + 1 / (2 * x)) x := by
  have hm : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (4 : ℝ)
  have hh := ((Real.hasDerivAt_log (show (4 : ℝ) * x ≠ 0 by positivity)).comp x hm).div_const
    (2 : ℝ)
  have hn : HasDerivAt (fun y : ℝ => Real.log (4 * y) / 2) (1 / (2 * x)) x := by
    convert hh using 1 <;> try rfl
    field_simp [hx.ne'] <;> ring
  have h := ((p732_log_hasDerivAt x hx).add hn).sub_const p732GammaDiff
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall (fun y => p732_oddG_eq y)

end


-- Arbitrary-index arithmetic of the platform coefficients.
noncomputable section
open Set MeasureTheory

private lemma p732_sin_block (m r : ℕ) (hr : r < 4) :
    Real.sin (2 * Real.pi * ((4 * m + r : ℕ) : ℝ) * (1 / 4)) =
      ch07Chi4 r := by
  rw [show 2 * Real.pi * ((4 * m + r : ℕ) : ℝ) * (1 / 4) =
      2 * Real.pi * (r : ℝ) * (1 / 4) + (m : ℝ) * (2 * Real.pi) by
    push_cast
    ring, Real.sin_add_nat_mul_two_pi]
  interval_cases r
  · norm_num [ch07Chi4]
  · rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) * (1 / 4) = Real.pi / 2 by
      norm_num <;> ring, Real.sin_pi_div_two] <;> norm_num [ch07Chi4]
  · rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) * (1 / 4) = Real.pi by
      norm_num <;> ring, Real.sin_pi] <;> norm_num [ch07Chi4]
  · rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) * (1 / 4) =
        Real.pi / 2 + Real.pi by norm_num <;> ring,
      Real.sin_add_pi, Real.sin_pi_div_two] <;> norm_num [ch07Chi4]

private lemma p732_zeta_bernoulli (k : ℕ) (hk : k ≠ 0) :
    ch07Zeta (2 * k) =
      (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 /
        ((2 * k).factorial : ℝ) * (bernoulli (2 * k) : ℝ) := by
  have h := hasSum_one_div_nat_pow_mul_cos hk (x := (0 : ℝ))
    (by norm_num : (0 : ℝ) ∈ Icc 0 1)
  change HasSum
    (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k) *
      Real.cos (2 * Real.pi * (n : ℝ) * 0))
    ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) / 2 /
      ((2 * k).factorial : ℝ) * bernoulliFun (2 * k) 0) at h
  rw [bernoulliFun_eval_zero] at h
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  have h0 : (1 : ℝ) / (0 : ℝ) ^ (2 * k) = 0 := by
    rw [zero_pow (by omega : 2 * k ≠ 0), div_zero]
  have he : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) = ch07Zeta (2 * k) := by
    rw [h.summable.tsum_eq_zero_add]
    simp only [Nat.cast_zero, h0, zero_add, ch07Zeta]
  exact he.symm.trans h.tsum_eq

private lemma p732_L_bernoulli (k : ℕ) (hk : k ≠ 0) :
    ch07L 4 ch07Chi4 (2 * k + 1) =
      (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k + 1) / 2 /
        ((2 * k + 1).factorial : ℝ) *
          bernoulliFun (2 * k + 1) (1 / 4) := by
  let f : ℕ → ℝ := fun n =>
    1 / (n : ℝ) ^ (2 * k + 1) *
      Real.sin (2 * Real.pi * (n : ℝ) * (1 / 4))
  have hf : HasSum f
      ((-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k + 1) / 2 /
        ((2 * k + 1).factorial : ℝ) *
          bernoulliFun (2 * k + 1) (1 / 4)) :=
    hasSum_one_div_nat_pow_mul_sin hk (x := (1 / 4 : ℝ)) (by norm_num)
  let e : ℕ × Fin 4 ≃ ℕ := (Nat.divModEquiv 4).symm
  have he : Summable (fun p : ℕ × Fin 4 => f (e p)) :=
    hf.summable.comp_injective e.injective
  have hblock (m : ℕ) :
      ch07LTerm 4 ch07Chi4 (2 * k + 1) m =
        ∑' r : Fin 4, f (e (m, r)) := by
    calc
      _ = ∑ r ∈ Finset.range 4, f (4 * m + r) := by
        unfold ch07LTerm
        apply Finset.sum_congr rfl
        intro r hr
        by_cases hz : 4 * m + r = 0
        · simp [f, hz]
        · simp only [f, if_neg hz, p732_sin_block m r (Finset.mem_range.mp hr)]
          ring
      _ = _ := by
        rw [tsum_fintype]
        change (∑ r ∈ Finset.range 4, f (4 * m + r)) =
          ∑ r : Fin 4, f (m * 4 + (r : ℕ))
        rw [Nat.mul_comm m 4]
        exact (Fin.sum_univ_eq_sum_range (fun r : ℕ => f (4 * m + r)) 4).symm
  unfold ch07L
  calc
    _ = ∑' m : ℕ, ∑' r : Fin 4, f (e (m, r)) := tsum_congr hblock
    _ = ∑' p : ℕ × Fin 4, f (e p) := he.tsum_prod.symm
    _ = ∑' n : ℕ, f n := e.tsum_eq f
    _ = _ := hf.tsum_eq

/-- Exact Bernoulli-polynomial form of every platform even coefficient.
No Euler--Maclaurin remainder or kernel jet is assumed here. -/
theorem entry_7_3_2_coefficient_bernoulli (k : ℕ) (hk : k ≠ 0) :
    ch07Coefficient 4 ch07Chi4 (2 * k) =
      (2 : ℝ) ^ (2 * (2 * k) + 1) *
        (bernoulli (2 * k) : ℝ) * bernoulliFun (2 * k + 1) (1 / 4) /
        (((2 * k : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ)) := by
  have hden : 2 * Real.pi / (2 : ℝ) = Real.pi := by ring
  unfold ch07Coefficient
  norm_num only [Nat.cast_ofNat]
  rw [hden, p732_zeta_bernoulli k hk, p732_L_bernoulli k hk]
  let d : ℕ := 2 * k
  let s : ℝ := (-1 : ℝ) ^ (k + 1)
  let B : ℝ := bernoulli d
  let C : ℝ := bernoulliFun (d + 1) (1 / 4)
  change 4 * Real.Gamma (d : ℝ) *
      (s * (2 * Real.pi) ^ d / 2 / (d.factorial : ℝ) * B) *
      (s * (2 * Real.pi) ^ (d + 1) / 2 / ((d + 1).factorial : ℝ) * C) /
      Real.pi ^ (2 * d + 1) =
    (2 : ℝ) ^ (2 * d + 1) * B * C /
      ((d : ℝ) * ((d + 1).factorial : ℝ))
  have hd : 0 < d := by dsimp only [d]; omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let j : ℕ := d - 1
  have hj : j + 1 = d := by dsimp only [j]; omega
  have hG : Real.Gamma (d : ℝ) = (j.factorial : ℝ) := by
    rw [← hj, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hfac : (d.factorial : ℝ) = (d : ℝ) * Real.Gamma (d : ℝ) := by
    rw [hG, ← hj, Nat.factorial_succ, Nat.cast_mul]
  have hD : (d.factorial : ℝ) ≠ 0 := by positivity
  have hE : ((d + 1).factorial : ℝ) ≠ 0 := by positivity
  have hG0 : Real.Gamma (d : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hdR).ne'
  have hpi : Real.pi ^ (2 * d + 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hsg : s * s = 1 := by
    dsimp only [s]
    rw [← pow_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega,
      pow_mul]
    norm_num
  have hp : (2 * Real.pi) ^ d * (2 * Real.pi) ^ (d + 1) =
      (2 : ℝ) ^ (2 * d + 1) * Real.pi ^ (2 * d + 1) := by
    rw [← pow_add, show d + (d + 1) = 2 * d + 1 by omega, mul_pow]
  calc
    _ = (Real.Gamma (d : ℝ) * (s * s) *
        ((2 * Real.pi) ^ d * (2 * Real.pi) ^ (d + 1)) * B * C) /
        ((d.factorial : ℝ) * ((d + 1).factorial : ℝ) * Real.pi ^ (2 * d + 1)) := by
      field_simp [hD, hE, hpi] <;> ring
    _ = _ := by
      rw [hsg, hp, hfac]
      field_simp [hdR.ne', hE, hG0, hpi] <;> ring

-- A single cell of Euler--Maclaurin, with no periodic-extension
-- regularity problem at integer boundaries.
private lemma p732_cell_parts (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (k : ℕ) (a h : ℝ) :
    h * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun (k + 1) t * g (a + h * t)) =
      bernoulliFun (k + 1) 1 * f (a + h) -
      bernoulliFun (k + 1) 0 * f a -
      ((k + 1 : ℕ) : ℝ) * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * f (a + h * t)) := by
  have ha (t : ℝ) : HasDerivAt (fun u : ℝ => a + h * u) h t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul h).const_add a
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => f (a + h * u))
      (g (a + h * t) * h) t := (hf (a + h * t)).comp t (ha t)
  have hb (t : ℝ) : HasDerivAt (bernoulliFun (k + 1))
      (((k + 1 : ℕ) : ℝ) * bernoulliFun k t) t := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_bernoulliFun (k + 1) t
  have hgc : Continuous (fun t : ℝ => g (a + h * t) * h) :=
    (hg.comp (by fun_prop : Continuous (fun t : ℝ => a + h * t))).mul continuous_const
  have hbc : Continuous (fun t : ℝ => ((k + 1 : ℕ) : ℝ) * bernoulliFun k t) :=
    continuous_const.mul (continuous_bernoulliFun k)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun t _ => hb t) (fun t _ => hd t)
    (hbc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)
  change (∫ t : ℝ in (0 : ℝ)..1,
      bernoulliFun (k + 1) t * (g (a + h * t) * h)) =
    bernoulliFun (k + 1) 1 * f (a + h * 1) -
    bernoulliFun (k + 1) 0 * f (a + h * 0) -
    (∫ t : ℝ in (0 : ℝ)..1,
      (((k + 1 : ℕ) : ℝ) * bernoulliFun k t) * f (a + h * t)) at hi
  have hleft :
      (∫ t : ℝ in (0 : ℝ)..1,
        bernoulliFun (k + 1) t * (g (a + h * t) * h)) =
      h * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun (k + 1) t * g (a + h * t)) := by
    rw [show (fun t : ℝ => bernoulliFun (k + 1) t * (g (a + h * t) * h)) =
        (fun t : ℝ => (bernoulliFun (k + 1) t * g (a + h * t)) * h) by
      funext t; ring, intervalIntegral.integral_mul_const, mul_comm]
  have hright :
      (∫ t : ℝ in (0 : ℝ)..1,
        (((k + 1 : ℕ) : ℝ) * bernoulliFun k t) * f (a + h * t)) =
      ((k + 1 : ℕ) : ℝ) * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * f (a + h * t)) := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hleft, hright, mul_one, mul_zero, add_zero] at hi
  exact hi

private def p732CellMoment (f : ℝ → ℝ) (k : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M,
    (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * f ((m : ℝ) * h + h * t))

/-- All higher Bernoulli boundary terms telescope over adjacent cells. -/
private lemma p732_moment_parts (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (k : ℕ) (hk : k ≠ 0) (h : ℝ) (M : ℕ) :
    h * p732CellMoment g (k + 1) h M =
      bernoulliFun (k + 1) 0 * (f ((M : ℝ) * h) - f 0) -
        ((k + 1 : ℕ) : ℝ) * p732CellMoment f k h M := by
  induction M with
  | zero => simp [p732CellMoment]
  | succ M ih =>
    have hc := p732_cell_parts f g hf hg k ((M : ℝ) * h) h
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega : k + 1 ≠ 1),
      show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    simp only [Nat.cast_add, Nat.cast_one] at hc
    simp only [p732CellMoment, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    linear_combination ih + hc

/-- The first cell identity expresses a right-endpoint sum in terms of
the zeroth and first Bernoulli moments. -/
private lemma p732_right_sum (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (h : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range M, f (((m : ℝ) + 1) * h)) =
      p732CellMoment f 0 h M + h * p732CellMoment g 1 h M +
        (f ((M : ℝ) * h) - f 0) / 2 := by
  induction M with
  | zero => simp [p732CellMoment]
  | succ M ih =>
    have hc := p732_cell_parts f g hf hg 0 ((M : ℝ) * h) h
    rw [show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    have hB1 : bernoulliFun 1 1 = (1 / 2 : ℝ) := by
      norm_num [bernoulliFun_one]
    have hB0 : bernoulliFun 1 0 = -(1 / 2 : ℝ) := by
      norm_num [bernoulliFun_one]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, hB1, hB0] at hc
    simp only [p732CellMoment, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    linear_combination ih - hc

-- Recover the asymptotic of a function from a derivative remainder,
-- using its independently established right-hand constant term.
private lemma p732_integrate_littleO (f g : ℝ → ℝ) (k : ℕ)
    (hf : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x)
    (hg : g =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ k)) :
    f =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (k + 1)) := by
  rw [isLittleO_iff] at hg ⊢
  intro ε hε
  have hm : {t : ℝ | ‖g t‖ ≤ ε * ‖t ^ k‖} ∈ nhdsWithin 0 (Ioi 0) := hg hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  have hI : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ, hδ, Subset.rfl⟩
  filter_upwards [hI] with x hx
  have hx0 : 0 < x := hx.1
  have hyset : Ioo (0 : ℝ) x ∈ nhdsWithin 0 (Ioi 0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨x, hx0, Subset.rfl⟩
  have hnorm : ∀ᶠ y in nhdsWithin 0 (Ioi 0),
      ‖f x - f y‖ ≤ ε * x ^ (k + 1) := by
    filter_upwards [hyset] with y hy
    have hder (t : ℝ) (ht : t ∈ Icc y x) : DifferentiableAt ℝ f t :=
      (hd t (hy.1.trans_le ht.1)).differentiableAt
    have hb (t : ℝ) (ht : t ∈ Icc y x) : ‖deriv f t‖ ≤ ε * x ^ k := by
      have ht0 : 0 < t := hy.1.trans_le ht.1
      have htδ : t ∈ Ioo (0 : ℝ) δ := ⟨ht0, ht.2.trans_lt hx.2⟩
      have htbound : ‖g t‖ ≤ ε * ‖t ^ k‖ := hsub htδ
      rw [Real.norm_eq_abs (t ^ k), abs_of_nonneg (pow_nonneg ht0.le _)] at htbound
      rw [(hd t ht0).deriv]
      exact htbound.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht.2 k) hε.le)
    have h := (convex_Icc y x).norm_image_sub_le_of_norm_deriv_le hder hb
      (show y ∈ Icc y x from ⟨le_rfl, hy.2.le⟩)
      (show x ∈ Icc y x from ⟨hy.2.le, le_rfl⟩)
    calc
      ‖f x - f y‖ ≤ (ε * x ^ k) * ‖x - y‖ := h
      _ = (ε * x ^ k) * (x - y) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.2.le)]
      _ ≤ (ε * x ^ k) * x := mul_le_mul_of_nonneg_left
        (by linarith [hy.1]) (mul_nonneg hε.le (pow_nonneg hx0.le _))
      _ = ε * x ^ (k + 1) := by rw [pow_succ]; ring
  have hc : Tendsto (fun _ : ℝ => f x) (nhdsWithin 0 (Ioi 0)) (nhds (f x)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun y : ℝ => ‖f x - f y‖)
      (nhdsWithin 0 (Ioi 0)) (nhds ‖f x‖) := by
    simpa only [sub_zero] using (hc.sub hf).norm
  have hle := le_of_tendsto hlim hnorm
  rw [Real.norm_eq_abs (x ^ (k + 1)), abs_of_nonneg (pow_nonneg hx0.le _)]
  exact hle

/-- The remaining derivative expansion is sufficient for the exact
second conjunct, with no additional normalization constant. -/
theorem entry_7_3_2_expansion_of_derivative (N : ℕ) (hN : 1 ≤ N)
    (hD : (fun x : ℝ =>
        ((∑' m : ℕ, entry732KernelSlope (((m : ℝ) + 1) * x)) + 1 / (2 * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient 4 ch07Chi4 (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
        =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N - 1))) :
    (fun x : ℝ => ch07OddG 4 ch07Chi4 x -
      ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 4 ch07Chi4 (2 * n) * x ^ (2 * n))
      =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
  let P : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 4 ch07Chi4 (2 * n) * x ^ (2 * n)
  let D : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc 1 N,
      ch07Coefficient 4 ch07Chi4 (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1)
  have hP0 : P 0 = 0 := by
    unfold P
    apply Finset.sum_eq_zero
    intro n hn
    have hn' : 2 * n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [zero_pow hn', mul_zero]
  have hPc : Continuous P := by dsimp only [P]; fun_prop
  have hPt : Tendsto P (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have ht : Tendsto P (nhds (0 : ℝ)) (nhds (P 0)) :=
      hPc.continuousAt.tendsto
    simpa only [hP0] using ht.mono_left
      (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
  have hPd (x : ℝ) : HasDerivAt P (D x) x := by
    unfold P D
    apply HasDerivAt.fun_sum
    intro n hn
    simpa only [mul_assoc] using
      (hasDerivAt_pow (2 * n) x).const_mul (ch07Coefficient 4 ch07Chi4 (2 * n))
  have h0 : Tendsto (fun x => ch07OddG 4 ch07Chi4 x - P x)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [sub_zero] using entry_7_3_2_oddG_tendsto_zero.sub hPt
  have h := p732_integrate_littleO _ _ (2 * N - 1) h0
    (fun x hx => (entry_7_3_2_oddG_hasDerivAt x hx).sub (hPd x)) hD
  simpa only [P, show 2 * N - 1 + 1 = 2 * N by omega] using h

end


-- Arbitrary kernel derivatives, with a uniform exponentially decreasing bound.
noncomputable section
open Set MeasureTheory

private abbrev p732J (j : ℕ) : ℝ → ℝ :=
  iteratedDeriv j entry732Kernel

private lemma p732_Ksmooth : ContDiff ℝ ⊤ entry732Kernel := by
  have he : ContDiff ℝ ⊤ (fun t : ℝ => Real.exp (-t)) := by fun_prop
  have hd : ContDiff ℝ ⊤ (fun t : ℝ => 1 + Real.exp (-t) ^ 2) :=
    contDiff_const.add (he.pow 2)
  exact he.div hd (fun t => by positivity)

private lemma p732_Jcontinuous (j : ℕ) : Continuous (p732J j) :=
  ContDiff.continuous_iteratedDeriv' j (p732_Ksmooth.of_le le_top)

private lemma p732_Jderiv (j : ℕ) (t : ℝ) :
    HasDerivAt (p732J j) (p732J (j + 1) t) t := by
  change HasDerivAt (iteratedDeriv j entry732Kernel)
    (iteratedDeriv (j + 1) entry732Kernel t) t
  rw [iteratedDeriv_succ]
  exact ((ContDiff.differentiable_iteratedDeriv' j
    (p732_Ksmooth.of_le le_top)) t).hasDerivAt

private lemma p732_Jzero : p732J 0 = entry732Kernel := iteratedDeriv_zero

private lemma p732_Jone : p732J 1 = entry732KernelSlope := by
  change iteratedDeriv (0 + 1) entry732Kernel = entry732KernelSlope
  rw [iteratedDeriv_succ, iteratedDeriv_zero]
  funext t
  exact (p732_kernel_hasDerivAt t).deriv

private lemma p732_Kzero : p732J 0 0 = 1 / 2 := by
  rw [p732_Jzero]
  norm_num [entry732Kernel]

private lemma p732_Konezero : p732J 1 0 = 0 := by
  rw [p732_Jone]
  norm_num [entry732KernelSlope]

private def p732Tan (t : ℝ) : ℝ :=
  (1 - Real.exp (-t) ^ 2) / (1 + Real.exp (-t) ^ 2)

private lemma p732_Tderiv (t : ℝ) :
    HasDerivAt p732Tan (1 - p732Tan t ^ 2) t := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def, mul_neg] using
      (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
  have hp := he.pow 2
  have hh := (hp.const_sub (1 : ℝ)).div (hp.const_add (1 : ℝ))
    (by positivity : 1 + Real.exp (-t) ^ 2 ≠ 0)
  convert hh using 1 <;> try rfl
  unfold p732Tan
  simp only [Pi.pow_apply]
  field_simp [show 1 + Real.exp (-t) ^ 2 ≠ 0 by positivity] <;> ring

private lemma p732_KTderiv (t : ℝ) :
    HasDerivAt entry732Kernel (-entry732Kernel t * p732Tan t) t := by
  convert p732_kernel_hasDerivAt t using 1
  unfold entry732Kernel entry732KernelSlope p732Tan
  field_simp [show 1 + Real.exp (-t) ^ 2 ≠ 0 by positivity] <;> ring

private def p732JetPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => (1 - Polynomial.X ^ 2) * (p732JetPoly n).derivative -
      Polynomial.X * p732JetPoly n

private lemma p732_Jpoly (n : ℕ) :
    p732J n = fun t => entry732Kernel t * (p732JetPoly n).eval (p732Tan t) := by
  induction n with
  | zero => simp [p732J, p732JetPoly]
  | succ n ih =>
    change iteratedDeriv (n + 1) entry732Kernel = _
    rw [iteratedDeriv_succ, show iteratedDeriv n entry732Kernel = _ from ih]
    funext t
    have hp := ((p732JetPoly n).hasDerivAt (p732Tan t)).comp t (p732_Tderiv t)
    have hd := (p732_KTderiv t).mul hp
    have he : deriv (fun t => entry732Kernel t * (p732JetPoly n).eval (p732Tan t)) t =
        (-entry732Kernel t * p732Tan t) * (p732JetPoly n).eval (p732Tan t) +
          entry732Kernel t * ((p732JetPoly n).derivative.eval (p732Tan t) *
            (1 - p732Tan t ^ 2)) := by
      first | exact hd.deriv | simpa [Function.comp_def, add_comm, mul_comm] using hd.deriv
    rw [he]
    simp only [p732JetPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    ring

private lemma p732_Tmem (t : ℝ) (ht : 0 ≤ t) : p732Tan t ∈ Icc (0 : ℝ) 1 := by
  have ha := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have ha2 : Real.exp (-t) ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos (-t)).le ha
  unfold p732Tan
  refine ⟨div_nonneg (sub_nonneg.mpr ha2) (by positivity), ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 1 + Real.exp (-t) ^ 2)).2
  nlinarith [sq_nonneg (Real.exp (-t))]

private lemma p732_Jbound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖p732J n t‖ ≤ C * Real.exp (-t) := by
  have hp : Continuous (fun y : ℝ => (p732JetPoly n).eval y) := by fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hp.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro t ht
  have hK : ‖entry732Kernel t‖ ≤ Real.exp (-t) := by
    unfold entry732Kernel
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (Real.exp_pos _).le (by nlinarith [sq_nonneg (Real.exp (-t))])
  have hP : ‖(p732JetPoly n).eval (p732Tan t)‖ ≤ max B 0 :=
    (hB _ (p732_Tmem t ht)).trans (le_max_left _ _)
  rw [p732_Jpoly, norm_mul]
  exact (mul_le_mul hK hP (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private lemma p732_Jend (n : ℕ) (h : ℝ) (hh : 0 < h) :
    Tendsto (fun M : ℕ => p732J n ((M : ℝ) * h)) atTop (nhds 0) := by
  obtain ⟨C, hC, hb⟩ := p732_Jbound n
  have hq := Real.exp_pos (-h)
  have hq1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have ht : Tendsto (fun M : ℕ => C * Real.exp (-((M : ℝ) * h))) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul C
    have heq : (fun M : ℕ => C * Real.exp (-((M : ℝ) * h))) =
        (fun M : ℕ => C * (Real.exp (-h)) ^ M) := by
      funext M
      rw [show -((M : ℝ) * h) = -(M : ℝ) * h by ring,
        p732_exp_pow h M]
    rw [heq]
    simpa only [mul_zero] using hpow
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun M => norm_nonneg _) (fun M => hb _ (by positivity)) ht

-- The Bernoulli-polynomial recurrence is a finite, purely algebraic identity.
private lemma p732_Bsum (n : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * bernoulliFun j x) =
      ((n + 1 : ℕ) : ℝ) * x ^ n := by
  have hB (j : ℕ) : Polynomial.aeval x (Polynomial.bernoulli j) = bernoulliFun j x := by
    rw [bernoulliFun, Polynomial.eval_map_algebraMap]
  calc
    _ = ∑ j ∈ Finset.range (n + 1),
        Polynomial.aeval x (((n + 1).choose j : ℚ) • Polynomial.bernoulli j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Algebra.smul_def, ← Polynomial.C_eq_algebraMap, Polynomial.aeval_mul,
        Polynomial.aeval_C, hB j] <;> simp only [map_natCast]
    _ = Polynomial.aeval x (∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose j : ℚ) • Polynomial.bernoulli j) := by
      rw [map_sum]
    _ = _ := by
      rw [Polynomial.sum_bernoulli, Polynomial.aeval_monomial] <;>
        simp only [map_natCast, map_add, map_one, Nat.cast_add, Nat.cast_one]

private def p732A (n : ℕ) : ℝ :=
  (bernoulliFun (n + 1) (3 / 4) - bernoulliFun (n + 1) (1 / 4)) /
    ((n + 1 : ℕ) : ℝ)

private lemma p732_Arec (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * p732A j) =
      (3 / 4 : ℝ) ^ (n + 1) - (1 / 4 : ℝ) ^ (n + 1) := by
  have hs : (∑ j ∈ Finset.range (n + 2), ((n + 2).choose j : ℝ) *
        (bernoulliFun j (3 / 4) - bernoulliFun j (1 / 4))) =
      ((n + 2 : ℕ) : ℝ) * ((3 / 4 : ℝ) ^ (n + 1) - (1 / 4 : ℝ) ^ (n + 1)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [p732_Bsum (n + 1) (3 / 4), p732_Bsum (n + 1) (1 / 4)]
  rw [Finset.sum_range_succ'] at hs
  simp only [bernoulliFun_zero, sub_self, mul_zero, add_zero] at hs
  apply mul_left_cancel₀ (show ((n + 2 : ℕ) : ℝ) ≠ 0 by positivity)
  rw [Finset.mul_sum, ← hs]
  apply Finset.sum_congr rfl
  intro j hj
  have hc : ((n + 2 : ℕ) : ℝ) * ((n + 1).choose j : ℝ) =
      ((n + 2).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) j
  unfold p732A
  rw [← mul_assoc, hc]
  field_simp [show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity] <;> ring

private def p732H (t : ℝ) : ℝ := entry732Kernel ((1 / 4 : ℝ) * t)

private lemma p732_Hsmooth (n : ℕ) : ContDiff ℝ n p732H := by
  unfold p732H
  exact (p732_Ksmooth.of_le le_top).comp
    (by fun_prop : ContDiff ℝ n (fun t : ℝ => (1 / 4 : ℝ) * t))

private lemma p732_Hidentity :
    (fun t : ℝ => p732H t * (Real.exp (1 * t) - 1)) =
      (fun t : ℝ => Real.exp ((3 / 4 : ℝ) * t) - Real.exp ((1 / 4 : ℝ) * t)) := by
  funext t
  let a := Real.exp ((1 / 4 : ℝ) * t)
  have ha : 0 < a := Real.exp_pos _
  have h4 : Real.exp (1 * t) = a ^ 4 := by
    dsimp only [a]
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  have h3 : Real.exp ((3 / 4 : ℝ) * t) = a ^ 3 := by
    dsimp only [a]
    rw [← Real.exp_nat_mul]
    congr 1 <;> norm_num <;> ring
  have hH : p732H t = a / (1 + a ^ 2) := by
    unfold p732H entry732Kernel
    rw [Real.exp_neg]
    change a⁻¹ / (1 + a⁻¹ ^ 2) = _
    field_simp [ha.ne', show 1 + a ^ 2 ≠ 0 by positivity,
      show 1 + a⁻¹ ^ 2 ≠ 0 by positivity] <;> ring
  rw [hH, h4, h3]
  change a / (1 + a ^ 2) * (a ^ 4 - 1) = a ^ 3 - a
  field_simp [show 1 + a ^ 2 ≠ 0 by positivity] <;> ring

private lemma p732_exp_smooth (c : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun t : ℝ => Real.exp (c * t)) := by fun_prop

private lemma p732_exp_iteratedDeriv (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (c * t)) =
      fun t => c ^ n * Real.exp (c * t) := by
  induction n with
  | zero =>
      funext t
      simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have he : HasDerivAt (fun y : ℝ => Real.exp (c * y))
          (Real.exp (c * t) * c) t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)
      calc
        deriv (fun y : ℝ => c ^ n * Real.exp (c * y)) t =
            c ^ n * (Real.exp (c * t) * c) := (he.const_mul (c ^ n)).deriv
        _ = c ^ (n + 1) * Real.exp (c * t) := by rw [pow_succ]; ring

private lemma p732_Hrec (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * iteratedDeriv j p732H 0) =
      (3 / 4 : ℝ) ^ (n + 1) - (1 / 4 : ℝ) ^ (n + 1) := by
  let E : ℝ → ℝ := fun t => Real.exp (1 * t) - 1
  have hE (j : ℕ) : ContDiff ℝ j E :=
    (p732_exp_smooth 1 j).sub contDiff_const
  have hdE (j : ℕ) : iteratedDeriv j E 0 = if j = 0 then 0 else 1 := by
    have hc : ContDiff ℝ j (fun _ : ℝ => (1 : ℝ)) := contDiff_const
    unfold E
    rw [iteratedDeriv_fun_sub (p732_exp_smooth 1 j).contDiffAt hc.contDiffAt,
      p732_exp_iteratedDeriv 1 j, iteratedDeriv_const]
    by_cases hj : j = 0 <;> simp [hj]
  have hh := congrArg (fun f : ℝ → ℝ => iteratedDeriv (n + 1) f 0) p732_Hidentity
  change iteratedDeriv (n + 1) (fun t => p732H t * E t) 0 =
    iteratedDeriv (n + 1)
      (fun t : ℝ => Real.exp ((3 / 4 : ℝ) * t) - Real.exp ((1 / 4 : ℝ) * t)) 0 at hh
  rw [iteratedDeriv_fun_mul (p732_Hsmooth (n + 1)).contDiffAt (hE (n + 1)).contDiffAt,
    iteratedDeriv_fun_sub (p732_exp_smooth (3 / 4) (n + 1)).contDiffAt
      (p732_exp_smooth (1 / 4) (n + 1)).contDiffAt,
    p732_exp_iteratedDeriv (3 / 4) (n + 1),
    p732_exp_iteratedDeriv (1 / 4) (n + 1)] at hh
  simp only [mul_zero, Real.exp_zero, mul_one] at hh
  rw [Finset.sum_range_succ] at hh
  have hz : iteratedDeriv (n + 1 - (n + 1)) E 0 = 0 := by
    rw [Nat.sub_self]
    simpa using hdE 0
  rw [hz, mul_zero, add_zero] at hh
  simp only [hdE] at hh
  calc
    _ = ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℝ) * iteratedDeriv j p732H 0 *
        (if n + 1 - j = 0 then 0 else 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [if_neg (by omega : n + 1 - j ≠ 0), mul_one]
    _ = _ := hh

private lemma p732_Hjet (n : ℕ) : iteratedDeriv n p732H 0 = p732A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := p732_Hrec n
    have h2 := p732_Arec n
    rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at h1 h2
    have he : (∑ j ∈ Finset.range n, ((n + 1).choose j : ℝ) * iteratedDeriv j p732H 0) =
        ∑ j ∈ Finset.range n, ((n + 1).choose j : ℝ) * p732A j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [he] at h1
    apply mul_left_cancel₀ (show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity)
    linarith only [h1, h2]

private lemma p732_Jvalue (n : ℕ) : p732J n 0 = (4 : ℝ) ^ n * p732A n := by
  have he : entry732Kernel = fun t => p732H (4 * t) := by
    funext t
    unfold p732H
    congr 1
    ring
  change iteratedDeriv n entry732Kernel 0 = _
  rw [he, iteratedDeriv_comp_const_mul (p732_Hsmooth n) 4]
  simp only [mul_zero, p732_Hjet]

private lemma p732_Jcoefficient (n : ℕ) (hn : n ≠ 0) :
    -bernoulliFun (2 * n) 0 / ((2 * n).factorial : ℝ) * p732J (2 * n) 0 =
      ch07Coefficient 4 ch07Chi4 (2 * n) * ((2 * n : ℕ) : ℝ) := by
  let d : ℕ := 2 * n
  have hd : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by dsimp [d]; omega)
  have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  have hs : (-1 : ℝ) ^ (d + 1) = -1 := by
    dsimp only [d]
    rw [pow_succ, pow_mul]
    norm_num
  have hB := bernoulliFun_eval_one_sub (k := d + 1) (x := (1 / 4 : ℝ))
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, hs, neg_one_mul] at hB
  rw [entry_7_3_2_coefficient_bernoulli n hn, p732_Jvalue, bernoulliFun_eval_zero]
  change -(bernoulli d : ℝ) / (d.factorial : ℝ) * ((4 : ℝ) ^ d * p732A d) =
    ((2 : ℝ) ^ (2 * d + 1) * (bernoulli d : ℝ) * bernoulliFun (d + 1) (1 / 4) /
      ((d : ℝ) * ((d + 1).factorial : ℝ))) * (d : ℝ)
  unfold p732A
  rw [hB, Nat.factorial_succ, Nat.cast_mul, pow_succ (2 : ℝ) (2 * d), pow_mul (2 : ℝ) 2 d]
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
  push_cast
  field_simp [hd, hd1, hf] <;> ring

-- The zeroth moment integrates exactly, by the fundamental theorem of calculus.
private lemma p732_Jmoment_zero (h : ℝ) (M : ℕ) :
    h * p732CellMoment (p732J 1) 0 h M = p732J 0 ((M : ℝ) * h) - p732J 0 0 := by
  induction M with
  | zero => simp [p732CellMoment]
  | succ M ih =>
    let a := (M : ℝ) * h
    have ha (t : ℝ) : HasDerivAt (fun u : ℝ => a + h * u) h t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul h).const_add a
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ => p732J 0 (a + h * u))
        (p732J 1 (a + h * t) * h) t := by
      simpa only [Function.comp_def] using
        (p732_Jderiv 0 (a + h * t)).comp t (ha t)
    have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t _ => hd t)
      (show IntervalIntegrable (fun t : ℝ => p732J 1 (a + h * t) * h) volume 0 1 from
        (((p732_Jcontinuous 1).comp (by fun_prop : Continuous (fun t : ℝ => a + h * t))).mul
          continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const, mul_one, mul_zero, add_zero] at hc
    dsimp only [a] at hc
    rw [show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    simp only [p732CellMoment, bernoulliFun_zero, one_mul, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    linear_combination ih + hc

private def p732Rem (k : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  h ^ k / (k.factorial : ℝ) * p732CellMoment (p732J (k + 1)) k h M

private def p732Boundary (n : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0 *
    (p732J (2 * n + 2) ((M : ℝ) * h) - p732J (2 * n + 2) 0)

private lemma p732_rem_step (k : ℕ) (hk : k ≠ 0) (h : ℝ) (M : ℕ) :
    p732Rem k h M + p732Rem (k + 1) h M =
      h ^ k / ((k + 1).factorial : ℝ) * bernoulliFun (k + 1) 0 *
        (p732J (k + 1) ((M : ℝ) * h) - p732J (k + 1) 0) := by
  have hc := p732_moment_parts (p732J (k + 1)) (p732J (k + 1 + 1))
    (p732_Jderiv (k + 1)) (p732_Jcontinuous (k + 1 + 1)) k hk h M
  have he : h ^ k / (k.factorial : ℝ) =
      h ^ k / ((k + 1).factorial : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity,
      show (k.factorial : ℝ) ≠ 0 by positivity] <;> ring
  have he' : h ^ (k + 1) / ((k + 1).factorial : ℝ) =
      h ^ k / ((k + 1).factorial : ℝ) * h := by rw [pow_succ]; ring
  unfold p732Rem
  rw [he, he']
  linear_combination (h ^ k / ((k + 1).factorial : ℝ)) * hc

private lemma p732_rem_pair (n : ℕ) (h : ℝ) (M : ℕ) :
    p732Rem (2 * n + 1) h M = p732Boundary n h M + p732Rem (2 * n + 3) h M := by
  have h1 := p732_rem_step (2 * n + 1) (by omega) h M
  have h2 := p732_rem_step (2 * n + 2) (by omega) h M
  have hz : bernoulliFun (2 * n + 3) 0 = 0 := by
    rw [bernoulliFun_eval_zero, bernoulli_eq_zero_of_odd (show Odd (2 * n + 3) from
      ⟨n + 1, by omega⟩) (by omega)]
    norm_num
  simp only [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at h1
  simp only [show 2 * n + 2 + 1 = 2 * n + 3 by omega, hz, mul_zero, zero_mul] at h2
  unfold p732Boundary
  linarith only [h1, h2]

private lemma p732_finite_em (N : ℕ) (h : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range M, p732J 1 (((m : ℝ) + 1) * h)) =
      p732CellMoment (p732J 1) 0 h M +
      (p732J 1 ((M : ℝ) * h) - p732J 1 0) / 2 +
      (∑ n ∈ Finset.range N, p732Boundary n h M) +
      p732Rem (2 * N + 1) h M := by
  induction N with
  | zero =>
    have hc := p732_right_sum (p732J 1) (p732J 2) (p732_Jderiv 1) (p732_Jcontinuous 2) h M
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_zero, add_zero, p732Rem,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one] 
    linarith only [hc]
  | succ N ih =>
    rw [Finset.sum_range_succ, show 2 * (N + 1) + 1 = 2 * N + 3 by omega]
    linarith only [ih, p732_rem_pair N h M]

-- The important uniform estimate: multiplying a cell moment by h removes
-- the apparent 1/h loss from summing an exponentially decaying majorant.
private lemma p732_moment_bound (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ∀ M : ℕ, h * ‖p732CellMoment (p732J j) k h M‖ ≤ C := by
  obtain ⟨A, hA, hAb⟩ := p732_Jbound j
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun k).continuousOn
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  refine ⟨2 * (B' * A), by positivity, ?_⟩
  intro h hh hg M
  let q := Real.exp (-h)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hcell (m : ℕ) :
      ‖∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * p732J j ((m : ℝ) * h + h * t)‖ ≤
        B' * A * q ^ m := by
    have hb (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖bernoulliFun k t * p732J j ((m : ℝ) * h + h * t)‖ ≤ B' * A * q ^ m := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have hb1 : ‖bernoulliFun k t‖ ≤ B' :=
        (hB t ⟨ht0, ht.2⟩).trans (le_max_left _ _)
      have hb2 := hAb ((m : ℝ) * h + h * t) (by positivity)
      have hex : Real.exp (-((m : ℝ) * h + h * t)) ≤ q ^ m := by
        dsimp only [q]
        rw [← p732_exp_pow]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hh.le ht0]
      rw [norm_mul]
      calc
        _ ≤ B' * (A * Real.exp (-((m : ℝ) * h + h * t))) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) hB'
        _ ≤ B' * (A * q ^ m) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hex hA) hB'
        _ = _ := by ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa only [sub_zero, abs_one, mul_one] using hI
  have hM : ‖p732CellMoment (p732J j) k h M‖ ≤
      (B' * A) * (∑ m ∈ Finset.range M, q ^ m) := by
    unfold p732CellMoment
    calc
      _ ≤ ∑ m ∈ Finset.range M,
          ‖∫ t : ℝ in (0 : ℝ)..1, bernoulliFun k t * p732J j ((m : ℝ) * h + h * t)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range M, B' * A * q ^ m :=
        Finset.sum_le_sum (fun m _ => hcell m)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hs := (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum (Finset.range M)
    (fun m _ => pow_nonneg hq.le m)
  rw [tsum_geometric_of_lt_one hq.le hq1] at hs
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hhq : h / (1 - q) ≤ 2 := (div_le_iff₀ hp).2 hg
  have hsum : h * (∑ m ∈ Finset.range M, q ^ m) ≤ 2 := by
    calc
      _ ≤ h * ((1 - q)⁻¹) := mul_le_mul_of_nonneg_left hs hh.le
      _ = h / (1 - q) := by ring
      _ ≤ _ := hhq
  calc
    _ ≤ h * ((B' * A) * (∑ m ∈ Finset.range M, q ^ m)) :=
      mul_le_mul_of_nonneg_left hM hh.le
    _ = (B' * A) * (h * (∑ m ∈ Finset.range M, q ^ m)) := by ring
    _ ≤ (B' * A) * 2 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hB' hA)
    _ = _ := by ring

private lemma p732_rem_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ∀ M : ℕ, ‖p732Rem (2 * N + 1) h M‖ ≤ C * h ^ (2 * N) := by
  obtain ⟨A, hA, hb⟩ := p732_moment_bound (2 * N + 1 + 1) (2 * N + 1)
  let d : ℝ := ((2 * N + 1).factorial : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨A / d, div_nonneg hA hd.le, ?_⟩
  intro h hh hg M
  unfold p732Rem
  change ‖h ^ (2 * N + 1) / d * p732CellMoment (p732J (2 * N + 1 + 1)) (2 * N + 1) h M‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (h ^ (2 * N + 1) / d),
    abs_of_nonneg (by positivity), pow_succ]
  calc
    _ = (h ^ (2 * N) / d) *
          (h * ‖p732CellMoment (p732J (2 * N + 1 + 1)) (2 * N + 1) h M‖) := by ring
    _ ≤ (h ^ (2 * N) / d) * A :=
      mul_le_mul_of_nonneg_left (hb h hh hg M) (by positivity)
    _ = _ := by ring

private lemma p732_range_Icc (F : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, F (n + 1)) = ∑ n ∈ Finset.Icc 1 N, F n := by
  have he : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h := Finset.sum_range_succ' F N
  rw [he, Finset.sum_insert (by simp)] at h
  linarith only [h]

private lemma p732_boundary_end (n : ℕ) (h : ℝ) (hh : 0 < h) :
    Tendsto (p732Boundary n h) atTop
      (nhds (ch07Coefficient 4 ch07Chi4 (2 * (n + 1)) *
        ((2 * (n + 1) : ℕ) : ℝ) * h ^ (2 * (n + 1) - 1))) := by
  have ht := ((p732_Jend (2 * n + 2) h hh).sub_const (p732J (2 * n + 2) 0)).const_mul
    (h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0)
  have he := p732_Jcoefficient (n + 1) (by omega)
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at he ⊢
  rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  have hv :
      (h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0) *
        (0 - p732J (2 * n + 2) 0) =
      ch07Coefficient 4 ch07Chi4 (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) *
        h ^ (2 * n + 1) := by
    linear_combination h ^ (2 * n + 1) * he
  rw [hv] at ht
  exact ht

private lemma p732_derivative_bound (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ‖((∑' m : ℕ, entry732KernelSlope (((m : ℝ) + 1) * h)) + 1 / (2 * h)) -
        ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 4 ch07Chi4 (2 * n) *
          ((2 * n : ℕ) : ℝ) * h ^ (2 * n - 1)‖ ≤ C * h ^ (2 * N) := by
  obtain ⟨C, hC, hb⟩ := p732_rem_bound N
  refine ⟨C, hC, ?_⟩
  intro h hh hg
  let D : ℕ → ℝ := fun n => ch07Coefficient 4 ch07Chi4 (2 * n) *
    ((2 * n : ℕ) : ℝ) * h ^ (2 * n - 1)
  have hs : Summable (fun m : ℕ => p732J 1 (((m : ℝ) + 1) * h)) := by
    have hq : 0 < Real.exp (-h) := Real.exp_pos _
    have hq1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
    have hgeom : Summable (fun m : ℕ => Real.exp (-h) ^ (m + 1)) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le hq1)
    apply hgeom.of_norm_bounded
    intro m
    rw [p732_Jone, ← p732_exp_index]
    exact p732_kernelSlope_bound _ (by positivity)
  have hS := hs.hasSum.tendsto_sum_nat
  have h0 := ((p732_Jend 0 h hh).sub_const (p732J 0 0)).div_const h
  have hM0 : Tendsto (fun M : ℕ => p732CellMoment (p732J 1) 0 h M) atTop
      (nhds ((0 - p732J 0 0) / h)) := by
    apply h0.congr
    intro M
    change (p732J 0 ((M : ℝ) * h) - p732J 0 0) / h = _
    apply (div_eq_iff hh.ne').2
    calc
      _ = h * p732CellMoment (p732J 1) 0 h M :=
        (p732_Jmoment_zero h M).symm
      _ = _ := by ring
  have hhalf := ((p732_Jend 1 h hh).sub_const (p732J 1 0)).div_const 2
  have hsum : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range N, p732Boundary n h M) atTop
      (nhds (∑ n ∈ Finset.range N, D (n + 1))) := by
    apply tendsto_finsetSum
    intro n hn
    exact p732_boundary_end n h hh
  have ht := (((hS.sub hM0).sub hhalf).sub hsum).norm
  have hnorm (M : ℕ) :
      ‖(∑ m ∈ Finset.range M, p732J 1 (((m : ℝ) + 1) * h)) -
        p732CellMoment (p732J 1) 0 h M -
        (p732J 1 ((M : ℝ) * h) - p732J 1 0) / 2 -
        (∑ n ∈ Finset.range N, p732Boundary n h M)‖ ≤ C * h ^ (2 * N) := by
    have he :
        (∑ m ∈ Finset.range M, p732J 1 (((m : ℝ) + 1) * h)) -
        p732CellMoment (p732J 1) 0 h M -
        (p732J 1 ((M : ℝ) * h) - p732J 1 0) / 2 -
        (∑ n ∈ Finset.range N, p732Boundary n h M) =
        p732Rem (2 * N + 1) h M := by
      linear_combination p732_finite_em N h M
    rw [he]
    exact hb h hh hg M
  have hle := le_of_tendsto' ht hnorm
  change ‖(∑' m : ℕ, p732J 1 (((m : ℝ) + 1) * h)) -
    (0 - p732J 0 0) / h - (0 - p732J 1 0) / 2 -
      (∑ n ∈ Finset.range N, D (n + 1))‖ ≤ C * h ^ (2 * N) at hle
  rw [p732_Kzero, p732_Konezero, p732_range_Icc D N, p732_Jone] at hle
  have he : (0 - (1 / 2 : ℝ)) / h = -(1 / (2 * h)) := by
    field_simp [hh.ne'] <;> ring
  rw [he, sub_neg_eq_add] at hle
  simp only [sub_self, zero_div, sub_zero] at hle
  exact hle

theorem entry_7_3_2_derivative_expansion (N : ℕ) (hN : 1 ≤ N) :
    (fun x : ℝ =>
        ((∑' m : ℕ, entry732KernelSlope (((m : ℝ) + 1) * x)) + 1 / (2 * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient 4 ch07Chi4 (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
        =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N - 1)) := by
  obtain ⟨C, hC, hb⟩ := p732_derivative_bound N
  have hO : (fun x : ℝ =>
        ((∑' m : ℕ, entry732KernelSlope (((m : ℝ) + 1) * x)) + 1 / (2 * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient 4 ch07Chi4 (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
      =O[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
    apply IsBigO.of_bound C
    have he := (p732_gap_limit 1).eventually
      (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [he, self_mem_nhdsWithin] with x hx hxpos
    have hx' : 0 < x := hxpos
    change (1 / 2 : ℝ) < (1 - Real.exp (-(1 : ℝ) * x)) / x at hx
    rw [neg_one_mul] at hx
    have hgap : x ≤ 2 * (1 - Real.exp (-x)) := by
      have hh := (lt_div_iff₀ hx').1 hx
      linarith
    rw [Real.norm_eq_abs (x ^ (2 * N)), abs_of_nonneg (pow_nonneg hx'.le _)]
    exact hb x hx' hgap
  exact hO.trans_isLittleO ((isLittleO_pow_pow (show 2 * N - 1 < 2 * N by omega)).mono
    (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds))

end


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped Topology BigOperators
theorem solution :
    (∀ x : ℝ, 0 < x → ch07PochConverges 4 x ∧
      ch07CFConverges ch07MinusNumerator (ch07MinusDenominator 4 x)
        (((Real.Gamma (1 / 4 : ℝ) / Real.Gamma (3 / 4 : ℝ)) * Real.exp (ch07OddG 4 ch07Chi4 x) /
          (2 * Real.sqrt x) : ℝ) : ℂ)) ∧
    ∀ N : ℕ, 1 ≤ N →
      (fun x : ℝ => ch07OddG 4 ch07Chi4 x -
        ∑ n ∈ Finset.Icc 1 N, ch07Coefficient 4 ch07Chi4 (2 * n) * x ^ (2 * n))
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
  refine ⟨entry_7_3_2_first_conjunct, ?_⟩
  intro N hN
  exact entry_7_3_2_expansion_of_derivative N hN (entry_7_3_2_derivative_expansion N hN)
