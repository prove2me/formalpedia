-- Prove2me | Definitions.hex_18.hex_46.Def_RNotes_PartI_Chapter14_Entry_14_3_2
-- name    : RNotes_PartI_Chapter14_Entry_14_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:02:39.575717+00:00
-- url     : https://prove2.me/theorems/18469d7f-f115-5bd9-98c4-f9899a055e67
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Entry_14_3_2
-- statement:
--   Support module `RNotes.PartI.Chapter14.Entry_14_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 51 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Entry_14_3_2 of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Definitions.hex_fa.hex_be.Def_RNotes_PartI_Chapter05_ThetaConstants
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 14.3.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.3.2.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_3_2` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_3_2

open RNotes RNotes.PartI.Chapter14


open Filter Set
open scoped Topology BigOperators
open RNotes.PartI.Chapter02.ProductDerivative
open RNotes.PartI.Chapter03.RRDegreeThreeTheta (split3Equiv qp_split3)
open RNotes.PartI.Chapter05.ThetaConstants
  (alternating_product_mul qPochhammerInfinity_neg_one_shift
    realQPoch_pos ofReal_realQPoch)
open RNotes.PartII.Chapter01.QPochhammerLogDerivative
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

noncomputable section

local notation "ip" => qPochhammerInfinity
local notation "P" => thetaPair212
local notation "T" => thetaLog212

private def E (z : ℂ) : ℂ := ip z z
private def Alt (z : ℂ) : ℂ := ip z (-z)
private def A (z : ℂ) : ℂ := z / (1-z)^2
private def AS (Q z : ℂ) : ℂ := ∑' n : ℕ, A (z*Q^n)
private def L (z : ℂ) : ℂ := AS z z
private def V (z : ℂ) : ℂ := 4*L (z^2)-L (-z)
private def S (Q z : ℂ) : ℂ := A z + AS Q (Q*z) + AS Q (Q/z)
private def ut (Q : ℂ) (n : ℕ) (z : ℂ) : ℂ := z*Q^n/(1-z*Q^n)
private def dt (Q : ℂ) (n : ℕ) (z : ℂ) : ℂ := Q^n/(1-z*Q^n)^2
private def U (Q z : ℂ) : ℂ := ∑' n : ℕ, ut Q n z
private def DU (Q z : ℂ) : ℂ := ∑' n : ℕ, dt Q n z

private theorem diskPow (z : ℂ) (hz : ‖z‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖z^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz hn

private theorem diskMul (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖z*w‖ < 1 := by
  rw [norm_mul]
  calc
    ‖z‖*‖w‖ ≤ ‖z‖*1 := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ < 1 := by simpa using hz

private theorem diskFactor (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1)
    (n : ℕ) : ‖z*Q^n‖ < 1 :=
  diskMul z (Q^n) hz (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg Q) hQ.le)

private theorem denNe (z : ℂ) (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro h
  have he : z = 1 := (sub_eq_zero.mp h).symm
  simp [he] at hz

private theorem nearNe {f : ℂ → ℂ} {z a : ℂ}
    (hf : ContinuousAt f z) (hn : f z ≠ a) :
    ∀ᶠ w in 𝓝 z, f w ≠ a := by
  have h : f z ∈ ({a} : Set ℂ)ᶜ := by simpa using hn
  simpa using hf.tendsto.eventually (isOpen_compl_singleton.mem_nhds h)

private theorem nearDisk {f : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hn : ‖f z‖ < 1) :
    ∀ᶠ w in 𝓝 z, ‖f w‖ < 1 := by
  have h : f z ∈ Metric.ball (0:ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hn
  simpa [Metric.mem_ball, dist_zero_right] using
    hf.tendsto.eventually (Metric.isOpen_ball.mem_nhds h)

private theorem ut_deriv (Q z : ℂ) (n : ℕ) (hn : 1-z*Q^n ≠ 0) :
    HasDerivAt (ut Q n) (dt Q n z) z := by
  have h := (hasDerivAt_id z).mul_const (Q^n)
  have h' := h.div ((hasDerivAt_const z (1:ℂ)).sub h) hn
  convert h' using 1 <;> (try rfl) <;> simp [ut, dt, id] <;> field_simp [hn] <;> ring

private theorem dt_bound (Q : ℂ) (hQ : ‖Q‖ < 1) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1) (z : ℂ) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖dt Q n z‖ ≤ (1-r)⁻¹^2 * ‖Q‖^n := by
  have hp : ‖Q‖^n ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
  have hzz : ‖z*Q^n‖ ≤ r := by
    rw [norm_mul, norm_pow]
    calc
      ‖z‖*‖Q‖^n ≤ r*1 := mul_le_mul hz hp (pow_nonneg (norm_nonneg Q) _) hr0
      _ = r := mul_one _
  have hd : 1-r ≤ ‖1-z*Q^n‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (z*Q^n)
    rw [norm_one] at hh
    linarith
  have hrp : 0 < 1-r := sub_pos.mpr hr
  rw [dt, norm_div, norm_pow, norm_pow]
  calc
    ‖Q‖^n / ‖1-z*Q^n‖^2 ≤ ‖Q‖^n / (1-r)^2 :=
      div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg Q) _)
        (pow_pos hrp _) (pow_le_pow_left₀ hrp.le hd 2)
    _ = _ := by rw [inv_pow]; ring

private theorem dt_summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => dt Q n z) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left ((1-‖z‖)⁻¹^2))
  exact dt_bound Q hQ ‖z‖ (norm_nonneg z) hz z le_rfl

private theorem ut_eq (Q z : ℂ) :
    U Q z = z * (∑' n : ℕ, lambertTerm z Q n) := by
  rw [U, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [ut, lambertTerm, mul_div_assoc]

private theorem AS_summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => A (z*Q^n)) := by
  apply ((dt_summable Q z hQ hz).mul_left z).congr
  intro n
  simp only [A, dt, mul_div_assoc]

private theorem mul_DU (Q z : ℂ) : z*DU Q z = AS Q z := by
  rw [DU, AS, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [dt, A, mul_div_assoc]

private theorem U_deriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (U Q) (DU Q z) z := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  let s := Metric.ball (0:ℂ) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hsc : IsPreconnected s := (convex_ball (0:ℂ) r).isPreconnected
  have hm (w : ℂ) (hw : w ∈ s) : ‖w‖ < r := by
    simpa [s, Metric.mem_ball, dist_zero_right] using hw
  have hzmem : z ∈ s := by simpa [s, Metric.mem_ball, dist_zero_right] using hzr
  have h0mem : (0:ℂ) ∈ s := by simpa [s, Metric.mem_ball] using hr0
  have hsum : Summable (fun n : ℕ => (1-r)⁻¹^2 * ‖Q‖^n) :=
    (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left _
  have h0sum : Summable (fun n : ℕ => ut Q n 0) := by simp [ut]
  exact hasDerivAt_tsum_of_isPreconnected hsum hs hsc
    (fun n w hw => ut_deriv Q w n (denNe _ (diskFactor Q w hQ ((hm w hw).trans hr) n)))
    (fun n w hw => dt_bound Q hQ r hr0.le hr w (hm w hw).le n)
    h0mem h0sum hzmem

private theorem AS_head (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    AS Q z = A z + AS Q (Q*z) := by
  unfold AS
  rw [(AS_summable Q z hQ hz).tsum_eq_zero_add]
  congr 1
  · simp
  · apply tsum_congr
    intro n
    rw [pow_succ]
    congr 1
    ring

private theorem AS_split (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    AS Q z = AS (Q^3) z + AS (Q^3) (z*Q) + AS (Q^3) (z*Q^2) := by
  let f : ℕ → ℂ := fun n => A (z*Q^n)
  have hf : Summable f := AS_summable Q z hQ hz
  have hs : Summable (fun p : Fin 3 × ℕ => f (split3Equiv p)) :=
    (split3Equiv.summable_iff (f := f)).mpr hf
  calc
    AS Q z = ∑' p : Fin 3 × ℕ, f (split3Equiv p) :=
      (split3Equiv.tsum_eq f).symm
    _ = ∑' i : Fin 3, ∑' n : ℕ, f (split3Equiv (i,n)) := hs.tsum_prod
    _ = ∑' i : Fin 3, AS (Q^3) (z*Q^i.val) := by
      apply tsum_congr
      intro i
      unfold AS
      apply tsum_congr
      intro n
      change A (z*Q^(3*n+i.val)) = A ((z*Q^i.val)*(Q^3)^n)
      congr 1
      rw [pow_add, pow_mul]
      ring
    _ = _ := by
      rw [tsum_fintype, Fin.sum_univ_three]
      simp

-- Absolute double-series interchange transforms the second-order Lambert
-- series into the moving-product weighted logarithmic derivative.
set_option maxHeartbeats 4000000 in
private theorem L_weighted (z : ℂ) (hz : ‖z‖ < 1) :
    L z = ∑' n : ℕ, ((n+1:ℕ):ℂ)*z^(n+1)/(1-z^(n+1)) := by
  let f : ℕ × ℕ → ℂ := fun p => ((p.2+1:ℕ):ℂ)*z^((p.1+1)*(p.2+1))
  let r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr : r < 1 := hz
  have hg : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one hr0 hr
  have hwr : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  have hw : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)*r^n) := by
    simpa only [pow_one, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hwr).add hg
  have hgn : Summable (fun n : ℕ => ‖r^n‖) :=
    hg.congr (fun n => (Real.norm_of_nonneg (pow_nonneg hr0 n)).symm)
  have hwn : Summable (fun n : ℕ => ‖((n+1:ℕ):ℝ)*r^n‖) := by
    apply hw.congr
    intro n
    exact (Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hr0 n))).symm
  have hmajor : Summable (fun p : ℕ × ℕ => r^p.1*(((p.2+1:ℕ):ℝ)*r^p.2)) :=
    summable_mul_of_summable_norm
      (f := fun n : ℕ => r^n) (g := fun n : ℕ => ((n+1:ℕ):ℝ)*r^n) hgn hwn
  have hf : Summable f := by
    apply Summable.of_norm_bounded hmajor
    rintro ⟨i,j⟩
    change ‖((j+1:ℕ):ℂ)*z^((i+1)*(j+1))‖ ≤ r^i*(((j+1:ℕ):ℝ)*r^j)
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have he : i+j ≤ (i+1)*(j+1) := by
      calc
        i+j ≤ i*j+i+j+1 := by omega
        _ = (i+1)*(j+1) := by ring
    calc
      ((j+1:ℕ):ℝ)*r^((i+1)*(j+1)) ≤ ((j+1:ℕ):ℝ)*r^(i+j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr.le he) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have hrow (i : ℕ) : (∑' j : ℕ, f (i,j)) = A (z^(i+1)) := by
    let w : ℂ := z^(i+1)
    have hw' : ‖w‖ < 1 := diskPow z hz (i+1) (by omega)
    have h := hasSum_coe_mul_geometric_of_norm_lt_one hw'
    have ht := h.summable.tsum_eq_zero_add
    rw [h.tsum_eq] at ht
    have hshift : (∑' j : ℕ, ((j+1:ℕ):ℂ)*w^(j+1)) = A w := by
      simpa only [A, Nat.cast_zero, zero_mul, zero_add] using ht.symm
    calc
      (∑' j : ℕ, f (i,j)) = ∑' j : ℕ, ((j+1:ℕ):ℂ)*w^(j+1) := by
        apply tsum_congr
        intro j
        change ((j+1:ℕ):ℂ)*z^((i+1)*(j+1)) =
          ((j+1:ℕ):ℂ)*(z^(i+1))^(j+1)
        rw [pow_mul]
      _ = A (z^(i+1)) := hshift
  have hcol (j : ℕ) :
      (∑' i : ℕ, f (i,j)) = ((j+1:ℕ):ℂ)*z^(j+1)/(1-z^(j+1)) := by
    calc
      (∑' i : ℕ, f (i,j)) =
          ∑' i : ℕ, (((j+1:ℕ):ℂ)*z^(j+1))*(z^(j+1))^i := by
        apply tsum_congr
        intro i
        change ((j+1:ℕ):ℂ)*z^((i+1)*(j+1)) =
          (((j+1:ℕ):ℂ)*z^(j+1))*(z^(j+1))^i
        rw [Nat.mul_comm (i+1) (j+1), pow_mul, pow_succ']
        ring
      _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (diskPow z hz (j+1) (by omega))] <;>
          rw [div_eq_mul_inv]
  calc
    L z = ∑' i : ℕ, A (z^(i+1)) := by
      unfold L AS
      apply tsum_congr
      intro i
      rw [pow_succ']
    _ = ∑' i : ℕ, ∑' j : ℕ, f (i,j) := tsum_congr (fun i => (hrow i).symm)
    _ = ∑' p : ℕ × ℕ, f p := hf.tsum_prod.symm
    _ = ∑' p : ℕ × ℕ, f p.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq f).symm
    _ = ∑' j : ℕ, ∑' i : ℕ, f (i,j) := hf.prod_symm.tsum_prod
    _ = _ := tsum_congr hcol

private theorem A_neg (z : ℂ) (hz : ‖z‖ < 1) :
    A (-z) = 4*A (z^2)-A z := by
  have h1 := denNe z hz
  have h2 : 1+z ≠ 0 := by simpa using denNe (-z) (by simpa using hz)
  have h3 := denNe (z^2) (diskPow z hz 2 (by decide))
  simp only [A, sub_neg_eq_add]
  field_simp [h1,h2,h3] <;> ring

private theorem V_series (z : ℂ) (hz : ‖z‖ < 1) :
    V z = AS (-z) z := by
  have h1 := AS_summable (z^2) (z^2) (diskPow z hz 2 (by decide))
    (diskPow z hz 2 (by decide))
  have hn : ‖-z‖ < 1 := by simpa using hz
  have h2 := AS_summable (-z) (-z) hn hn
  unfold V L AS
  rw [← tsum_mul_left, ← (h1.mul_left (4:ℂ)).tsum_sub h2]
  apply tsum_congr
  intro n
  have hd := diskFactor (-z) z hn hz n
  have hsq : (z*(-z)^n)^2 = z^2*(z^2)^n := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, neg_sq]
  have hneg : -(z*(-z)^n) = (-z)*(-z)^n := by ring
  rw [← hsq, ← hneg]
  rw [A_neg (z*(-z)^n) hd] <;> ring


private theorem S_difference (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    1+4*(V z-3*V (z^3)) = 4*(S (-(z^3)) z-S (-(z^3)) (-1)) := by
  have h3 := diskPow z hz 3 (by decide)
  have h2 := diskPow z hz 2 (by decide)
  have hn : ‖-z‖ < 1 := by simpa using hz
  have hQ : ‖-(z^3)‖ < 1 := by simpa using h3
  have hs := AS_split (-z) z hn hz
  rw [show (-z)^3 = -(z^3) by ring, show z*(-z) = -(z^2) by ring,
    show z*(-z)^2 = z^3 by ring] at hs
  have ha := AS_head (-(z^3)) z hQ hz
  have hdiv : -(z^3)/z = -(z^2) := by field_simp [hz0] <;> ring
  rw [V_series z hz, V_series (z^3) h3, hs]
  unfold S
  rw [← ha, hdiv, show -(z^3)*(-1:ℂ) = z^3 by ring,
    show -(z^3)/(-1:ℂ) = z^3 by ring]
  norm_num [A] <;> ring

private theorem pair_ne (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hz1 : z ≠ 1) (h1 : ‖Q*z‖ < 1) (h2 : ‖Q/z‖ < 1) :
    P Q z ≠ 0 := by
  rw [thetaPair_head212 Q z hQ]
  change (1-z)*(ip (Q*z) Q*ip (Q/z) Q) ≠ 0
  exact mul_ne_zero (sub_ne_zero.mpr hz1.symm)
    (mul_ne_zero (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h1 hQ)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h2 hQ))

private theorem avoid_orbit (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : P Q z ≠ 0) : ∀ m : ℤ, z ≠ Q^m := by
  intro m hm
  apply hz
  rw [hm]
  have ho := orbit_predicate_transport212 Q 1 hQ0 one_ne_zero
    (fun w => P Q w = 0) (by
      intro w hw
      change P Q (Q*w) = 0 ↔ P Q w = 0
      rw [thetaPair_shift212 Q w hQ hQ0 hw]
      simp [hw]) m
  simpa using ho.mpr (thetaPair_one212 Q hQ)

-- Compute T from the head-separated product. Only the two shifted
-- q-Pochhammer arguments need to be in the disk; z itself may be -1.
private theorem T_formula (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (h1 : ‖Q*z‖ < 1) (h2 : ‖Q/z‖ < 1) :
    T Q z = z/(1-z) + U Q (Q*z) - U Q (Q/z) := by
  have hn1 := qPochhammerInfinity_ne_zero_of_norm_lt_one (Q*z) Q h1 hQ
  have hn2 := qPochhammerInfinity_ne_zero_of_norm_lt_one (Q/z) Q h2 hQ
  have hn3 : 1-z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hd1 := hasDerivAt_qPochhammerInfinity h1 hQ
  have hd2 := hasDerivAt_qPochhammerInfinity h2 hQ
  have hg1 : HasDerivAt (fun w : ℂ => Q*w) Q z := by
    simpa using (hasDerivAt_id z).const_mul Q
  have hg2 : HasDerivAt (fun w : ℂ => Q/w) (-Q/z^2) z := by
    convert (hasDerivAt_const z Q).div (hasDerivAt_id z) hz0 using 1 <;> (try rfl) <;>
      simp [id] <;> ring
  have hp1 := hd1.comp z hg1
  have hp2 := hd2.comp z hg2
  have hd := ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)).mul (hp1.mul hp2)
  have he : (fun w : ℂ => (1-w)*(ip (Q*w) Q*ip (Q/w) Q)) = P Q := by
    funext w
    exact (thetaPair_head212 Q w hQ).symm
  have hdp : deriv (P Q) z =
      -1*(ip (Q*z) Q*ip (Q/z) Q) +
      (1-z)*((-ip (Q*z) Q*(∑' n : ℕ, lambertTerm (Q*z) Q n)*Q)*ip (Q/z) Q +
        ip (Q*z) Q*(-ip (Q/z) Q*(∑' n : ℕ, lambertTerm (Q/z) Q n)*(-Q/z^2))) := by
    have hdd := hd.deriv
    change deriv (fun w : ℂ => (1-w)*(ip (Q*w) Q*ip (Q/w) Q)) z = _ at hdd
    rw [he] at hdd
    simpa only [Function.comp_apply, id, Pi.sub_apply, Pi.mul_apply, zero_sub] using hdd
  unfold thetaLog212
  rw [logDeriv_apply, hdp, thetaPair_head212 Q z hQ, ut_eq, ut_eq]
  change -z * (_ / ((1-z)*(ip (Q*z) Q*ip (Q/z) Q))) = _
  have halg (p r l m : ℂ) (hp : p ≠ 0) (hr : r ≠ 0) :
      -z * ((-1*(p*r) + (1-z)*((-p*l*Q)*r +
        p*(-r*m*(-Q/z^2)))) / ((1-z)*(p*r))) =
        z/(1-z) + (Q*z)*l - (Q/z)*m := by
    field_simp [hz0, hp, hr, hn3] <;> ring
  exact halg _ _ _ _ hn1 hn2

private theorem T_deriv (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (h1 : ‖Q*z‖ < 1) (h2 : ‖Q/z‖ < 1) :
    HasDerivAt (T Q) (S Q z/z) z := by
  have hg1 : HasDerivAt (fun w : ℂ => Q*w) Q z := by
    simpa using (hasDerivAt_id z).const_mul Q
  have hg2 : HasDerivAt (fun w : ℂ => Q/w) (-Q/z^2) z := by
    convert (hasDerivAt_const z Q).div (hasDerivAt_id z) hz0 using 1 <;> (try rfl) <;>
      simp [id] <;> ring
  have hu1 := (U_deriv Q (Q*z) hQ h1).comp z hg1
  have hu2 := (U_deriv Q (Q/z) hQ h2).comp z hg2
  have hn3 : 1-z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hu0 : HasDerivAt (fun w : ℂ => w/(1-w)) (1/(1-z)^2) z := by
    have he : ut (1:ℂ) 0 = (fun w : ℂ => w/(1-w)) := by
      funext w
      simp [ut]
    simpa only [he, dt, pow_zero, mul_one] using
      ut_deriv (1:ℂ) z 0 (by simpa using hn3)
  have hd := (hu0.add hu1).sub hu2
  have hd' : HasDerivAt (fun w : ℂ => w/(1-w) + U Q (Q*w) - U Q (Q/w))
      (S Q z/z) z := by
    convert hd using 1 <;> (try rfl)
    unfold S A
    have hm1 := mul_DU Q (Q*z)
    have hm2 := mul_DU Q (Q/z)
    rw [← hm1, ← hm2]
    field_simp [hz0] <;> ring
  apply hd'.congr_of_eventuallyEq
  filter_upwards [nearNe (f := fun w : ℂ => w) continuousAt_id hz0,
    nearNe (f := fun w : ℂ => w) continuousAt_id hz1,
    nearDisk hg1.continuousAt h1, nearDisk hg2.continuousAt h2] with w hw0 hw1 hw2 hw3
  exact T_formula Q w hQ hw0 hw1 hw2 hw3

-- Differentiate the theta-addition theorem at w = z with fixed y = z^-1
-- and fixed third argument -1. All four denominator factors are nonzero.
set_option maxHeartbeats 2000000 in
private theorem differentiated_addition (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hQ0 : Q ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (h1 : ‖Q*z‖ < 1) (h2 : ‖Q/z‖ < 1)
    (hn : P Q (-z) ≠ 0) :
    S Q z-S Q (-1) = E Q^4*P Q (-z)^2/(P Q z^2*P Q (-1)^2) := by
  let a : ℂ := z⁻¹
  let b : ℂ := -1
  have ha : a ≠ 0 := inv_ne_zero hz0
  have hb : b ≠ 0 := by norm_num [b]
  have hza : z*a = 1 := by simp [a,hz0]
  have hzb : z*b = -z := by simp [b]
  have hzab : z*a*b = b := by rw [hza,one_mul]
  have hp := pair_ne Q z hQ hz1 h1 h2
  have hpb : P Q b ≠ 0 := pair_ne Q b hQ (by norm_num [b])
    (by simpa [b] using hQ) (by simpa [b] using hQ)
  have hpaeq : P Q a = -P Q z/z := thetaPair_inv212 Q z hQ hQ0 hz0
  have hpa : P Q a ≠ 0 := by rw [hpaeq]; exact div_ne_zero (neg_ne_zero.mpr hp) hz0
  have hpabeq : P Q (a*b) = P Q (-z)/z := by
    have he : a*b = (-z)⁻¹ := by simp [a,b]
    rw [he,thetaPair_inv212 Q (-z) hQ hQ0 (neg_ne_zero.mpr hz0)]
    simp
  have hpab : P Q (a*b) ≠ 0 := by rw [hpabeq]; exact div_ne_zero hn hz0
  let G : ℂ → ℂ := fun w => 1+T Q w+T Q a+T Q b-T Q (w*a*b)
  let B : ℂ → ℂ := fun w => P Q w*P Q a*P Q b*P Q (w*a*b)
  let C : ℂ → ℂ := fun w => E Q^2*P Q (w*a)*P Q (w*b)*P Q (a*b)
  have hda : HasDerivAt (fun w : ℂ => w*a) a z := by
    simpa using (hasDerivAt_id z).mul_const a
  have hdb : HasDerivAt (fun w : ℂ => w*b) b z := by
    simpa using (hasDerivAt_id z).mul_const b
  have hdab : HasDerivAt (fun w : ℂ => w*a*b) (a*b) z := hda.mul_const b
  have hdp : DifferentiableAt ℂ (P Q) z := thetaPair_differentiableAt212 Q z hQ hz0
  have hdpab : DifferentiableAt ℂ (P Q) (z*a*b) :=
    thetaPair_differentiableAt212 Q _ hQ (mul_ne_zero (mul_ne_zero hz0 ha) hb)
  have hdpab' := hdpab.comp z hdab.differentiableAt
  have he : (fun w => G w * B w) =ᶠ[𝓝 z] C := by
    filter_upwards [nearNe (f := fun w : ℂ => w) continuousAt_id hz0,
      nearNe hdp.continuousAt hp,
      nearNe hdpab'.continuousAt (show P Q (z*a*b) ≠ 0 by rw [hzab]; exact hpb)] with w hw hwp hwab
    have hh := theta_addition212 Q w a b hQ hQ0 hw ha hb
      (avoid_orbit Q w hQ hQ0 hwp) (avoid_orbit Q a hQ hQ0 hpa)
      (avoid_orbit Q b hQ hQ0 hpb) (avoid_orbit Q (a*b) hQ hQ0 hpab)
      (avoid_orbit Q (w*a*b) hQ hQ0 hwab)
    change G w = C w / B w at hh
    exact (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hwp hpa) hpb) hwab)).mp hh
  have hB0 : B z ≠ 0 := by
    dsimp [B]
    rw [hzab]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp hpa) hpb) hpb
  have hC0 : C z = 0 := by
    simp [C,hza,thetaPair_one212 Q hQ]
  have hG0 : G z = 0 := by
    have hh : G z*B z = C z := he.eq_of_nhds
    rw [hC0] at hh
    exact (mul_eq_zero.mp hh).resolve_right hB0
  have hTz := T_deriv Q z hQ hz0 hz1 h1 h2
  have hTb : HasDerivAt (T Q) (S Q b/b) (z*a*b) := by
    rw [hzab]
    exact T_deriv Q b hQ hb (by norm_num [b]) (by simpa [b] using hQ) (by simpa [b] using hQ)
  have ht := hTb.comp z hdab
  have hG : HasDerivAt G ((S Q z-S Q b)/z) z := by
    convert (((((hasDerivAt_const z (1:ℂ)).add hTz).add
      (hasDerivAt_const z (T Q a))).add (hasDerivAt_const z (T Q b))).sub ht) using 1 <;> (try rfl)
    simp [a,b] <;> field_simp [hz0] <;> ring
  have hB : DifferentiableAt ℂ B z :=
    (((hdp.mul_const (P Q a)).mul_const (P Q b)).mul hdpab')
  have hP1 : HasDerivAt (P Q) (-(E Q)^2) (z*a) := by
    rw [hza]
    have hd := (thetaPair_differentiableAt212 Q 1 hQ one_ne_zero).hasDerivAt
    rw [thetaPair_deriv_one212 Q hQ] at hd
    exact hd
  have hPza := hP1.comp z hda
  have hPzb := ((thetaPair_differentiableAt212 Q (z*b) hQ
    (mul_ne_zero hz0 hb)).comp z hdb.differentiableAt).hasDerivAt
  have hC : HasDerivAt C (-(E Q)^4*P Q (-z)^2/z^2) z := by
    convert (((hPza.const_mul (E Q^2)).mul hPzb).mul_const (P Q (a*b))) using 1 <;> (try rfl)
    simp only [Function.comp_apply, hza, hzb, thetaPair_one212 Q hQ,
      mul_zero, zero_mul, zero_add, add_zero, hpabeq, a]
    field_simp [hz0] <;> ring
  have hGB := hG.mul hB.hasDerivAt
  have hh := he.deriv_eq
  change deriv (G * B) z = deriv C z at hh
  rw [hGB.deriv, hC.deriv, hG0, zero_mul, add_zero] at hh
  have hBval : B z = -(P Q z)^2*(P Q b)^2/z := by
    dsimp [B]
    rw [hzab,hpaeq]
    ring
  have hd : P Q z^2*P Q b^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hpb)
  change S Q z-S Q b = _
  apply (eq_div_iff hd).mpr
  calc
    (S Q z-S Q b)*(P Q z^2*P Q b^2) =
        -z^2*(((S Q z-S Q b)/z)*B z) := by
          rw [hBval]
          field_simp [hz0] <;> ring
    _ = -z^2*(-(E Q)^4*P Q (-z)^2/z^2) := by rw [hh]
    _ = _ := by field_simp [hz0] <;> ring

private theorem phi_product (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    phi z = ip (-z) (z^2)^2 * E (z^2) := by
  have h : phi z = ramanujanTheta z z := by
    unfold phi ramanujanTheta
    apply tsum_congr
    intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq z z z hz0 hz0 (by ring) n]
    simp [hz0]
  rw [h, ramanujanTheta_eq_thetaProduct z z hz0 hz0
    (by rw [← pow_two]; exact diskPow z hz 2 (by decide))]
  simp only [ramanujanThetaProduct, ← pow_two z, E]
  ring

private theorem phi_alt (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    phi z*Alt z = E (-z) := by
  have h := qPochhammerInfinity_even_odd (-z) (-z) (by simpa using hz)
  have he : E (-z) = ip (-z) (z^2)*E (z^2) := by
    simpa [E,neg_sq,← pow_two] using h
  calc
    phi z*Alt z = (Alt z*ip (-z) (z^2))*(ip (-z) (z^2)*E (z^2)) := by
      rw [phi_product z hz0 hz]; ring
    _ = E (-z) := by rw [Alt, alternating_product_mul z hz,one_mul,← he]

private theorem alt_split (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    Alt z = P (-(z^3)) z * Alt (z^3) := by
  have h := qp_split3 z (-z) (by simpa using hz)
  change ip z (-z) = ip z ((-z)^3)*ip (z*(-z)) ((-z)^3)*
    ip (z*(-z)^2) ((-z)^3) at h
  rw [show (-z)^3 = -(z^3) by ring, show z*(-z) = -(z^2) by ring,
    show z*(-z)^2 = z^3 by ring] at h
  change ip z (-z) = (ip z (-(z^3))*ip (-(z^3)/z) (-(z^3)))*ip (z^3) (-(z^3))
  rw [show -(z^3)/z = -(z^2) by field_simp [hz0] <;> ring]
  exact h

private theorem E_split (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    E (-z) = P (-(z^3)) (-z) * E (-(z^3)) := by
  have h := qp_split3 (-z) (-z) (by simpa using hz)
  change ip (-z) (-z) = ip (-z) ((-z)^3)*ip ((-z)*(-z)) ((-z)^3)*
    ip ((-z)*(-z)^2) ((-z)^3) at h
  rw [show (-z)^3 = -(z^3) by ring, show (-z)*(-z) = z^2 by ring,
    show (-z)*(-z)^2 = -(z^3) by ring] at h
  change ip (-z) (-z) = (ip (-z) (-(z^3))*ip (-(z^3)/(-z)) (-(z^3)))*ip (-(z^3)) (-(z^3))
  rw [show -(z^3)/(-z) = z^2 by field_simp [hz0] <;> ring]
  exact h

private theorem pair_minus_one (z : ℂ) (hz : ‖z‖ < 1) :
    P (-(z^3)) (-1) = 2*Alt (z^3)^2 := by
  have hQ : ‖-(z^3)‖ < 1 := by simpa using diskPow z hz 3 (by decide)
  change ip (-1) (-(z^3))*ip (-(z^3)/(-1)) (-(z^3)) = _
  rw [qPochhammerInfinity_neg_one_shift (-(z^3)) hQ]
  simp [Alt, pow_two] <;> ring

-- The actual degree-three theta Lambert identity, rather than a
-- hypothesis on the antiderivative.
set_option maxHeartbeats 2000000 in
private theorem theta_lambert (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    phi z^2 * phi (z^3)^2 = 1+4*(V z-3*V (z^3)) := by
  let Q : ℂ := -(z^3)
  have hQ : ‖Q‖ < 1 := by simpa [Q] using diskPow z hz 3 (by decide)
  have hQ0 : Q ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 hz0)
  have h3 := diskPow z hz 3 (by decide)
  have h2 := diskPow z hz 2 (by decide)
  have hz1 : z ≠ 1 := by intro h; simp [h] at hz
  have hzn : -z ≠ 1 := by
    intro h
    have hh : ‖-z‖ < 1 := by simpa using hz
    simp [h] at hh
  have h1 : ‖Q*z‖ < 1 := by
    rw [show Q*z = -(z^4) by dsimp [Q]; ring]
    simpa using diskPow z hz 4 (by decide)
  have h2' : ‖Q/z‖ < 1 := by
    rw [show Q/z = -(z^2) by dsimp [Q]; field_simp [hz0] <;> ring]
    simpa using h2
  have hn : P Q (-z) ≠ 0 := pair_ne Q (-z) hQ hzn
    (by simpa using h1) (by simpa using h2')
  have hp := pair_ne Q z hQ hz1 h1 h2'
  have hb : P Q (-1) ≠ 0 := pair_ne Q (-1) hQ (by norm_num)
    (by simpa using hQ) (by simpa using hQ)
  have hd : P Q z^2 * P Q (-1)^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hb)
  have hs := differentiated_addition Q z hQ hQ0 hz0 hz1 h1 h2' hn
  have hAlt : Alt z = P Q z*Alt (z^3) := alt_split z hz0 hz
  have hE : E (-z) = P Q (-z)*E Q := E_split z hz0 hz
  have hB : P Q (-1) = 2*Alt (z^3)^2 := pair_minus_one z hz
  have hprod : phi z*phi (z^3)*P Q z*Alt (z^3)^2 = E Q^2*P Q (-z) := by
    calc
      _ = (phi z*Alt z)*(phi (z^3)*Alt (z^3)) := by rw [hAlt]; ring
      _ = _ := by
        rw [phi_alt z hz0 hz, phi_alt (z^3) (pow_ne_zero 3 hz0) h3,hE]
        change P Q (-z)*E Q*E Q = _
        ring
  have hsq : phi z^2*phi (z^3)^2*(P Q z^2*P Q (-1)^2) =
      4*E Q^4*P Q (-z)^2 := by
    calc
      _ = 4*(phi z*phi (z^3)*P Q z*Alt (z^3)^2)^2 := by rw [hB]; ring
      _ = _ := by rw [hprod]; ring
  rw [S_difference z hz0 hz]
  change phi z^2*phi (z^3)^2 = 4*(S Q z-S Q (-1))
  apply mul_right_cancel₀ hd
  rw [hsq,hs]
  field_simp [hd] <;> ring

private theorem psi_product (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    psi z = E (z^2)^2/E z := by
  have hg : psi z = E (z^2)*ip (-z) z :=
    RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct z hz
  have hm : E z*ip (-z) z = E (z^2) := qPochhammerInfinity_mul_neg z z hz
  have he : E z ≠ 0 := eulerPochhammerInfinity_ne_zero z hz
  apply (eq_div_iff he).mpr
  calc
    psi z * E z = E (z^2)*(E z*ip (-z) z) := by rw [hg]; ring
    _ = E (z^2)^2 := by rw [hm]; ring

private theorem E_deriv (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt E (-E z*L z/z) z := by
  have h := hasDerivAt_movingProduct 1 1 (by decide) (by decide) hz
  have hw := mul_movingLambertSum 1 1 (by decide) z
  have hL : z*movingLambertSum 1 1 z = L z := by
    rw [hw,L_weighted z hz]
    apply tsum_congr
    intro n
    simp [weightedLambertTerm, Nat.add_comm]
  have he : movingProduct 1 1 = E := by
    funext w
    simp [movingProduct,E]
  rw [he] at h
  convert h using 1
  rw [← hL]
  field_simp [hz0] <;> ring

private theorem Elog_deriv (t : ℝ) (ht0 : t ≠ 0) (ht : |t| < 1) :
    HasDerivAt (fun w : ℂ => Complex.log (E w)) (-L (t:ℂ)/(t:ℂ)) (t:ℂ) := by
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0
  have hd : ‖(t:ℂ)‖ < 1 := by simpa using ht
  have he : E (t:ℂ) ≠ 0 := eulerPochhammerInfinity_ne_zero _ hd
  have hp : E (t:ℂ) ∈ Complex.slitPlane := by
    change ip (t:ℂ) (t:ℂ) ∈ Complex.slitPlane
    rw [← ofReal_realQPoch t t ht]
    exact Complex.ofReal_mem_slitPlane.mpr (realQPoch_pos t t ht ht)
  have h := (E_deriv (t:ℂ) hc hd).clog hp
  convert h using 1
  field_simp [hc,he] <;> ring

private def W (z : ℂ) : ℂ := 2*Complex.log (E (z^2))-Complex.log (E (-z))
private def F (z : ℂ) : ℂ := Complex.log z + 4*(W (z^3)-W z)

private theorem W_deriv (t : ℝ) (ht0 : 0 < t) (ht : t < 1) :
    HasDerivAt W (-V (t:ℂ)/(t:ℂ)) (t:ℂ) := by
  have ht2 : 0 < t^2 := by positivity
  have ht2lt : t^2 < 1 := pow_lt_one₀ ht0.le ht (by decide)
  have h1 := Elog_deriv (t^2) ht2.ne' (by simpa [abs_of_pos ht2] using ht2lt)
  have h2 := Elog_deriv (-t) (neg_ne_zero.mpr ht0.ne') (by simpa [abs_of_pos ht0] using ht)
  push_cast at h1 h2
  have hp := h1.comp (t:ℂ) (hasDerivAt_pow 2 (t:ℂ))
  have hn := h2.comp (t:ℂ) (hasDerivAt_id (t:ℂ)).neg
  have h := (hp.const_mul (2:ℂ)).sub hn
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  convert h using 1 <;> (try rfl)
  simp only [V, Nat.cast_ofNat, pow_one]
  field_simp [hc] <;> ring

private theorem W_exp (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    Complex.exp (W z) = psi (-z) := by
  have h1 : E (z^2) ≠ 0 := eulerPochhammerInfinity_ne_zero _ (diskPow z hz 2 (by decide))
  have h2 : E (-z) ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using hz)
  rw [W, show (2:ℂ)*Complex.log (E (z^2)) = Complex.log (E (z^2)) +
    Complex.log (E (z^2)) by ring, Complex.exp_sub,Complex.exp_add,
    Complex.exp_log h1, Complex.exp_log h2,
    psi_product (-z) (neg_ne_zero.mpr hz0) (by simpa using hz),neg_sq] <;> ring

private theorem F_deriv (t : ℝ) (ht0 : 0 < t) (ht : t < 1) :
    HasDerivAt F (phi (t:ℂ)^2*phi ((t:ℂ)^3)^2/(t:ℂ)) (t:ℂ) := by
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hd : ‖(t:ℂ)‖ < 1 := by simpa [abs_of_pos ht0] using ht
  have h3 : 0 < t^3 := by positivity
  have h3lt : t^3 < 1 := pow_lt_one₀ ht0.le ht (by decide)
  have hw3 := W_deriv (t^3) h3 h3lt
  push_cast at hw3
  have hw3' := hw3.comp (t:ℂ) (hasDerivAt_pow 3 (t:ℂ))
  have hw := W_deriv t ht0 ht
  have hl := Complex.hasDerivAt_log (Complex.ofReal_mem_slitPlane.mpr ht0)
  have h := hl.add ((hw3'.sub hw).const_mul (4:ℂ))
  convert h using 1 <;> (try rfl)
  rw [theta_lambert (t:ℂ) hc hd]
  simp only [Nat.cast_ofNat]
  field_simp [hc] <;> ring

private theorem F_exp (t : ℝ) (ht0 : 0 < t) (ht : t < 1) :
    (Real.rpow t (1/4) : ℂ)*psi (-((t:ℂ)^3))/psi (-(t:ℂ)) =
      Complex.exp (F (t:ℂ)/4) := by
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hd : ‖(t:ℂ)‖ < 1 := by simpa [abs_of_pos ht0] using ht
  have hp : Complex.exp (Complex.log (t:ℂ)/4) = (Real.rpow t (1/4):ℂ) := by
    have hr : Real.rpow t (1/4) = Real.exp (Real.log t * (1/4)) :=
      Real.rpow_def_of_pos ht0 (1/4)
    rw [hr,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_log ht0.le]
    congr 1 <;> push_cast <;> ring
  unfold F
  rw [show (Complex.log (t:ℂ)+4*(W ((t:ℂ)^3)-W (t:ℂ)))/4 =
    Complex.log (t:ℂ)/4+W ((t:ℂ)^3)-W (t:ℂ) by ring,
    Complex.exp_sub,Complex.exp_add,hp,
    W_exp ((t:ℂ)^3) (pow_ne_zero 3 hc) (diskPow _ hd 3 (by decide)),
    W_exp (t:ℂ) hc hd]


/-- Entry 14.3.2: `entry_14_3_2` holds for all parameters. -/
theorem entry_14_3_2  : RNotes.PartI.Chapter14.entry_14_3_2  := by
  unfold RNotes.PartI.Chapter14.entry_14_3_2
  refine ⟨F, ?_, ?_⟩
  · intro q hq
    rcases hq with ⟨h0,h1⟩
    simpa only [Complex.ofReal_pow] using F_deriv q h0 h1
  · intro q hq
    rcases hq with ⟨h0,h1⟩
    exact F_exp q h0 h1

end

end RNotes.PartI.Chapter14.Entry_14_3_2


