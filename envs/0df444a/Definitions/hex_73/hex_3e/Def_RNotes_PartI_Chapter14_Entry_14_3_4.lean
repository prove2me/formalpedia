-- Prove2me | Definitions.hex_73.hex_3e.Def_RNotes_PartI_Chapter14_Entry_14_3_4
-- name    : RNotes_PartI_Chapter14_Entry_14_3_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:04:03.909738+00:00
-- url     : https://prove2.me/theorems/733e4a9a-617f-5afa-b933-357c66bf3d9f
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Entry_14_3_4
-- statement:
--   Support module `RNotes.PartI.Chapter14.Entry_14_3_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 49 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Entry_14_3_4 of the rnote repository at 10f18208.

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
# Part I, Entry 14.3.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.3.4.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_3_4` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_3_4

open RNotes RNotes.PartI.Chapter14

-- The general differentiated-addition and logarithmic-derivative helpers
-- below are adapted from the pinned sibling Entry_14_3_2.lean. They are
-- reproduced locally because its corresponding declarations are private.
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

-- The even/odd split of the absolutely summable second-order Lambert sum.
private theorem L_even4 (z : ℂ) (hz : ‖z‖ < 1) :
    L z = AS (z^2) z + L (z^2) := by
  have h2 := diskPow z hz 2 (by decide)
  let f : ℕ → ℂ := fun n => A (z*z^n)
  have heq (n : ℕ) : f (2*n) = A (z*(z^2)^n) := by
    dsimp [f]
    rw [pow_mul]
  have hoq (n : ℕ) : f (2*n+1) = A (z^2*(z^2)^n) := by
    dsimp [f]
    rw [pow_add, pow_mul, pow_one]
    congr 1
    ring
  have he : Summable (fun n : ℕ => f (2*n)) :=
    (AS_summable (z^2) z h2 hz).congr (fun n => (heq n).symm)
  have ho : Summable (fun n : ℕ => f (2*n+1)) :=
    (AS_summable (z^2) (z^2) h2 h2).congr (fun n => (hoq n).symm)
  calc
    L z = ∑' n : ℕ, f n := rfl
    _ = (∑' n : ℕ, f (2*n)) + (∑' n : ℕ, f (2*n+1)) :=
      (tsum_even_add_odd he ho).symm
    _ = AS (z^2) z + L (z^2) := by
      change (∑' n : ℕ, f (2*n)) + (∑' n : ℕ, f (2*n+1)) =
        (∑' n : ℕ, A (z*(z^2)^n)) +
          (∑' n : ℕ, A (z^2*(z^2)^n))
      rw [tsum_congr heq, tsum_congr hoq]

private theorem AS_neg4 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    AS Q (-Q) = 4*L (Q^2)-L Q := by
  have h2 := diskPow Q hQ 2 (by decide)
  have h1 := AS_summable (Q^2) (Q^2) h2 h2
  have h0 := AS_summable Q Q hQ hQ
  unfold L AS
  rw [← tsum_mul_left, ← (h1.mul_left (4:ℂ)).tsum_sub h0]
  apply tsum_congr
  intro n
  have hn : ‖Q*Q^n‖ < 1 := diskFactor Q Q hQ hQ n
  rw [show (-Q)*Q^n = -(Q*Q^n) by ring,
    show Q^2*(Q^2)^n = (Q*Q^n)^2 by
      rw [mul_pow, ← pow_mul Q 2 n, ← pow_mul Q n 2, Nat.mul_comm 2 n]]
  exact A_neg (Q*Q^n) hn

private theorem S_difference4 (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    1+8*(L z-4*L (z^4)) = 4*(S (z^2) z-S (z^2) (-1)) := by
  have h2 := diskPow z hz 2 (by decide)
  have ha := AS_head (z^2) z h2 hz
  have hsplit := L_even4 z hz
  have hdiv : z^2/z = z := by field_simp [hz0] <;> ring
  unfold S
  rw [← ha, hdiv,
    show z^2*(-1:ℂ) = -(z^2) by ring,
    show z^2/(-1:ℂ) = -(z^2) by ring,
    AS_neg4 (z^2) h2, show (z^2)^2 = z^4 by ring]
  norm_num [A] <;> linear_combination 8*hsplit

private theorem E_even4 (z : ℂ) (hz : ‖z‖ < 1) :
    E z = ip z (z^2) * E (z^2) := by
  simpa [E, ← pow_two] using qPochhammerInfinity_even_odd z z hz

private theorem E_neg_even4 (z : ℂ) (hz : ‖z‖ < 1) :
    E (-z) = ip (-z) (z^2) * E (z^2) := by
  simpa [E, neg_sq, ← pow_two] using
    qPochhammerInfinity_even_odd (-z) (-z) (by simpa using hz)

private theorem even_plus4 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ip Q (Q^2) * ip (-Q) Q = 1 := by
  have h2 := diskPow Q hQ 2 (by decide)
  have hn : E (Q^2) ≠ 0 := eulerPochhammerInfinity_ne_zero _ h2
  have he := E_even4 Q hQ
  have hm : E Q * ip (-Q) Q = E (Q^2) :=
    qPochhammerInfinity_mul_neg Q Q hQ
  apply mul_right_cancel₀ hn
  calc
    (ip Q (Q^2) * ip (-Q) Q) * E (Q^2) =
        (ip Q (Q^2) * E (Q^2)) * ip (-Q) Q := by ring
    _ = E (Q^2) := by rw [← he, hm]
    _ = 1 * E (Q^2) := by ring

-- Jacobi's four-square Lambert identity by the differentiated addition
-- theorem, at base Q=z² and point z (not the degree-three specialization).
set_option maxHeartbeats 2000000 in
private theorem theta_lambert4 (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    phi z^4 = 1+8*(L z-4*L (z^4)) := by
  let Q : ℂ := z^2
  have hQ : ‖Q‖ < 1 := diskPow z hz 2 (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hz0
  have hz1 : z ≠ 1 := by intro h; simp [h] at hz
  have hzn : -z ≠ 1 := by
    intro h
    have hh : ‖-z‖ < 1 := by simpa using hz
    simp [h] at hh
  have hdiv : Q/z = z := by dsimp [Q]; field_simp [hz0] <;> ring
  have hdivn : Q/(-z) = -z := by rw [div_neg, hdiv]
  have h1 : ‖Q*z‖ < 1 := by
    rw [show Q*z = z^3 by dsimp [Q]; ring]
    exact diskPow z hz 3 (by decide)
  have h2 : ‖Q/z‖ < 1 := by rw [hdiv]; exact hz
  have hp := pair_ne Q z hQ hz1 h1 h2
  have hn : P Q (-z) ≠ 0 := pair_ne Q (-z) hQ hzn
    (by simpa only [mul_neg, norm_neg] using h1)
    (by simpa only [div_neg, norm_neg] using h2)
  have hb : P Q (-1) ≠ 0 := pair_ne Q (-1) hQ (by norm_num)
    (by simpa using hQ) (by simpa using hQ)
  have hd : P Q z^2 * P Q (-1)^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hb)
  have hs := differentiated_addition Q z hQ hQ0 hz0 hz1 h1 h2 hn
  have hpz : P Q z = (ip z Q)^2 := by
    change ip z Q * ip (Q/z) Q = _
    rw [hdiv]
    ring
  have hpn : P Q (-z) = (ip (-z) Q)^2 := by
    change ip (-z) Q * ip (Q/(-z)) Q = _
    rw [hdivn]
    ring
  have hpb : P Q (-1) = 2*(ip (-Q) Q)^2 := by
    change ip (-1) Q * ip (Q/(-1)) Q = _
    rw [qPochhammerInfinity_neg_one_shift Q hQ]
    simp [pow_two] <;> ring
  have hm : ip z Q * ip (-z) Q = ip Q (Q^2) :=
    qPochhammerInfinity_mul_neg z Q hQ
  have hu := even_plus4 Q hQ
  have hprod : P Q z * P Q (-z) * P Q (-1) = 2 := by
    rw [hpz, hpn, hpb]
    calc
      _ = 2*(ip z Q * ip (-z) Q * ip (-Q) Q)^2 := by ring
      _ = _ := by rw [hm, hu]; norm_num
  have hphi : phi z = E Q * P Q (-z) := by
    rw [phi_product z hz0 hz, hpn]
    change (ip (-z) Q)^2 * E Q = E Q * (ip (-z) Q)^2
    ring
  have hsq : phi z^4 * (P Q z^2 * P Q (-1)^2) =
      4*E Q^4*P Q (-z)^2 := by
    rw [hphi]
    calc
      _ = E Q^4*P Q (-z)^2*(P Q z*P Q (-z)*P Q (-1))^2 := by ring
      _ = _ := by rw [hprod]; ring
  rw [S_difference4 z hz0 hz]
  change phi z^4 = 4*(S Q z-S Q (-1))
  apply mul_right_cancel₀ hd
  rw [hsq, hs]
  field_simp [hd] <;> ring

private theorem E_neg_relation4 (z : ℂ) (hz : ‖z‖ < 1) :
    E z * E (-z) * E ((z^2)^2) = (E (z^2))^3 := by
  have h2 := diskPow z hz 2 (by decide)
  have hm := qPochhammerInfinity_mul_neg z (z^2) h2
  calc
    _ = (ip z (z^2)*ip (-z) (z^2)*E ((z^2)^2))*(E (z^2))^2 := by
      rw [E_even4 z hz, E_neg_even4 z hz]
      ring
    _ = _ := by rw [hm, ← E_even4 (z^2) h2]; ring

private theorem psi_ratio4 (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    psi (-z) / psi (z^2) = E z / E (z^4) := by
  have h2 := diskPow z hz 2 (by decide)
  have h22 := diskPow (z^2) h2 2 (by decide)
  have hn : E (-z) ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using hz)
  have he2 : E (z^2) ≠ 0 := eulerPochhammerInfinity_ne_zero _ h2
  have he22 : E ((z^2)^2) ≠ 0 := eulerPochhammerInfinity_ne_zero _ h22
  calc
    _ = (E (z^2))^3 / (E (-z) * (E ((z^2)^2))^2) := by
      rw [psi_product (-z) (neg_ne_zero.mpr hz0) (by simpa using hz),
        psi_product (z^2) (pow_ne_zero 2 hz0) h2, neg_sq]
      field_simp [hn, he2, he22] <;> ring
    _ = E z / E ((z^2)^2) := by
      rw [← E_neg_relation4 z hz]
      field_simp [hn, he22] <;> ring
    _ = _ := by rw [show (z^2)^2 = z^4 by ring]

private def F4 (z : ℂ) : ℂ :=
  Complex.log z - 8*(Complex.log (E z)-Complex.log (E (z^4)))

private theorem F4_deriv (t : ℝ) (ht0 : 0 < t) (ht : t < 1) :
    HasDerivAt F4 (phi (t:ℂ)^4/(t:ℂ)) (t:ℂ) := by
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hd : ‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using ht
  have h4 : 0 < t^4 := by positivity
  have h4lt : t^4 < 1 := pow_lt_one₀ ht0.le ht (by decide)
  have he := Elog_deriv t ht0.ne' (by simpa [abs_of_pos ht0] using ht)
  have he4 := Elog_deriv (t^4) h4.ne' (by simpa [abs_of_pos h4] using h4lt)
  push_cast at he4
  have he4' := he4.comp (t:ℂ) (hasDerivAt_pow 4 (t:ℂ))
  have hl := Complex.hasDerivAt_log (Complex.ofReal_mem_slitPlane.mpr ht0)
  have h := hl.sub ((he.sub he4').const_mul (8:ℂ))
  convert h using 1 <;> (try rfl)
  rw [theta_lambert4 (t:ℂ) hc hd]
  simp only [Nat.cast_ofNat]
  field_simp [hc] <;> ring

private theorem F4_exp (t : ℝ) (ht0 : 0 < t) (ht : t < 1) :
    psi (-(t:ℂ)) / psi ((t:ℂ)^2) =
      (Real.rpow t (1/8):ℂ) * Complex.exp (-F4 (t:ℂ)/8) := by
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hd : ‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] using ht
  have he : E (t:ℂ) ≠ 0 := eulerPochhammerInfinity_ne_zero _ hd
  have he4 : E ((t:ℂ)^4) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero _ (diskPow _ hd 4 (by decide))
  have hp : Complex.exp (Complex.log (t:ℂ)/8) = (Real.rpow t (1/8):ℂ) := by
    have hr : Real.rpow t (1/8) = Real.exp (Real.log t * (1/8)) :=
      Real.rpow_def_of_pos ht0 (1/8)
    rw [hr, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_log ht0.le]
    congr 1 <;> push_cast <;> ring
  rw [psi_ratio4 (t:ℂ) hc hd, ← hp, F4,
    show -(Complex.log (t:ℂ)-8*(Complex.log (E (t:ℂ))-
        Complex.log (E ((t:ℂ)^4))))/8 =
      (Complex.log (E (t:ℂ))-Complex.log (E ((t:ℂ)^4)))-
        Complex.log (t:ℂ)/8 by ring,
    Complex.exp_sub, Complex.exp_sub, Complex.exp_log he, Complex.exp_log he4]
  field_simp [he4, Complex.exp_ne_zero (Complex.log (t:ℂ)/8)] <;> ring

/-- Entry 14.3.4: `entry_14_3_4` holds for all parameters. -/
theorem entry_14_3_4  : RNotes.PartI.Chapter14.entry_14_3_4  := by
  unfold RNotes.PartI.Chapter14.entry_14_3_4
  refine ⟨F4, ?_, ?_⟩
  · intro q hq
    rcases hq with ⟨h0,h1⟩
    exact F4_deriv q h0 h1
  · intro q hq
    rcases hq with ⟨h0,h1⟩
    exact F4_exp q h0 h1

end

end RNotes.PartI.Chapter14.Entry_14_3_4


