-- Prove2me | Definitions.hex_77.hex_23.Def_RNotes_PartI_Chapter18_Entry_18_2_5
-- name    : RNotes_PartI_Chapter18_Entry_18_2_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:02:17.877087+00:00
-- url     : https://prove2.me/theorems/7723020a-8ff5-53b6-ba8a-e8f553d0c7fe
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_5
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_5 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.5

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.5.
The statement is the proposition `RNotes.PartI.Chapter18.entry05` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_5

open RNotes RNotes.PartI.Chapter18

/-! The private analytic helpers below are copied from the pinned proof of Entry
18.2.1; only the reciprocal half-period specialization is new. -/

open Filter
open scoped Topology BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup
open RNotes.PartII.Chapter01.QPochhammerLogDerivative

private noncomputable def H181 (Q z : ℂ) : ℂ :=
  ∑' n : ℕ, z^(n+1)/(1-Q^(n+1))

private noncomputable def D181 (Q z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n+1 : ℕ) : ℂ)*z^n/(1-Q^(n+1))

private lemma normPow_lt181 {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    ‖z^(n+1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (by omega)

private lemma denLower181 (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-‖Q‖ ≤ ‖1-Q^(n+1)‖ := by
  have hpow : ‖Q‖^(n+1) ≤ ‖Q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
  have h := norm_sub_norm_le (1:ℂ) (Q^(n+1))
  rw [norm_one, norm_pow] at h
  linarith

private lemma den_ne181 (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-Q^(n+1) ≠ 0 := by
  exact norm_pos_iff.mp ((sub_pos.mpr hQ).trans_le (denLower181 Q hQ n))

private lemma Dmajor181 (Q : ℂ) (hQ : ‖Q‖ < 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)*r^n/(1-‖Q‖)) := by
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (r := r) (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr)).summable
  have hg' : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)*r^n) := by
    simpa only [Nat.choose_one_right] using hg
  simpa only [div_eq_mul_inv] using hg'.mul_right (1-‖Q‖)⁻¹

private lemma Dbound181 (Q z : ℂ) (hQ : ‖Q‖ < 1)
    {r : ℝ} (hzr : ‖z‖ ≤ r) (n : ℕ) :
    ‖((n+1 : ℕ) : ℂ)*z^n/(1-Q^(n+1))‖ ≤
      ((n+1 : ℕ) : ℝ)*r^n/(1-‖Q‖) := by
  rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)*‖z‖^n/(1-‖Q‖) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) (denLower181 Q hQ n)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr _) (by positivity))
      (sub_nonneg.mpr hQ.le)

private lemma Dsummable181 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℂ)*z^n/(1-Q^(n+1))) :=
  (Dmajor181 Q hQ (norm_nonneg z) hz).of_norm_bounded
    (Dbound181 Q z hQ le_rfl)

private lemma Hderiv181 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (H181 Q) (D181 Q z) z := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hm : z ∈ Metric.ball (0:ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hzr
  have hzero : (0:ℂ) ∈ Metric.ball (0:ℂ) r := Metric.mem_ball_self hr0
  unfold H181 D181
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) => w^(n+1)/(1-Q^(n+1)))
    (g' := fun (n : ℕ) (w : ℂ) => ((n+1 : ℕ) : ℂ)*w^n/(1-Q^(n+1)))
    (u := fun n : ℕ => ((n+1 : ℕ) : ℝ)*r^n/(1-‖Q‖))
    (t := Metric.ball (0:ℂ) r) (y₀ := (0:ℂ)) (y := z)
    (Dmajor181 Q hQ hr0.le hr) Metric.isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected ?_ ?_ hzero ?_ hm
  · intro n w _
    simpa using (hasDerivAt_pow (n+1) w).div_const (1-Q^(n+1))
  · intro n w hw
    have hw' : ‖w‖ < r := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    exact Dbound181 Q w hQ hw'.le n
  · simp [pow_succ]

/-- Absolute convergence permits exchanging the two geometric summations. -/
private lemma Hlambert181 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    H181 Q z = z * ∑' n : ℕ, lambertTerm z Q n := by
  let t : ℕ × ℕ → ℂ := fun p => z^(p.1+1)*(Q^(p.1+1))^p.2
  have ht : Summable t := by
    have ha := summable_geometric_of_lt_one (norm_nonneg z) hz
    have hb := summable_geometric_of_lt_one (norm_nonneg Q) hQ
    apply (ha.mul_of_nonneg hb (fun n => pow_nonneg (norm_nonneg z) n)
      (fun n => pow_nonneg (norm_nonneg Q) n)).of_norm_bounded
    intro p
    dsimp only [t]
    rw [norm_mul, norm_pow, norm_pow, norm_pow]
    have h₁ : ‖z‖^(p.1+1) ≤ ‖z‖^p.1 :=
      pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)
    have h₂ : ‖Q‖^(p.1+1) ≤ ‖Q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
    exact mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)
  have hrow (n : ℕ) : (∑' j : ℕ, t (n,j)) = z^(n+1)/(1-Q^(n+1)) := by
    change (∑' j : ℕ, z^(n+1)*(Q^(n+1))^j) = _
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (normPow_lt181 hQ n)]
    ring
  have hcol (j : ℕ) : (∑' n : ℕ, t (n,j)) = z * lambertTerm z Q j := by
    have hj : ‖z*Q^j‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg z)
        (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt hz
    calc
      _ = ∑' n : ℕ, (z*Q^j)*(z*Q^j)^n := by
        apply tsum_congr
        intro n
        rw [← pow_succ']
        simp only [t, mul_pow, ← pow_mul, Nat.mul_comm]
      _ = _ := by
        rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hj]
        unfold lambertTerm
        ring
  unfold H181
  calc
    _ = ∑' p : ℕ × ℕ, t p := by
      rw [ht.tsum_prod]
      exact tsum_congr (fun n => (hrow n).symm)
    _ = ∑' p : ℕ × ℕ, t p.swap := by
      symm
      exact (Equiv.prodComm ℕ ℕ).tsum_eq t
    _ = ∑' j : ℕ, z * lambertTerm z Q j := by
      rw [ht.prod_symm.tsum_prod]
      exact tsum_congr hcol
    _ = _ := by rw [tsum_mul_left]

private lemma poch_ne181 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    qPochhammerInf z Q ≠ 0 :=
  qPochhammerInfinity_ne_zero z Q hQ
    (qPochhammerFactor_ne_zero_of_norm_lt_one hz hQ)

private lemma pochLog181 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    logDeriv (fun w => qPochhammerInf w Q) z = -H181 Q z/z := by
  have h := logDeriv_qPochhammerInfinity hz hQ
  change logDeriv (fun w => qPochhammerInf w Q) z =
    -∑' n : ℕ, lambertTerm z Q n at h
  rw [h, Hlambert181 Q z hQ hz]
  field_simp [hz0] <;> ring

private lemma pairLogScaled181 (Q c z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hc0 : c ≠ 0) (hz0 : z ≠ 0) (hc : ‖c*z‖ < 1) (hz : ‖Q/z‖ < 1) :
    -z*logDeriv (fun w => qPochhammerInf (c*w) Q * qPochhammerInf (Q/w) Q) z =
      H181 Q (c*z)-H181 Q (Q/z) := by
  have hd₁ : HasDerivAt (fun w : ℂ => c*w) c z := by
    first | (have hsimpa_aux := (hasDerivAt_id z).const_mul c; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul c; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id z).const_mul c | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul c) | simpa only [mul_one] using (hasDerivAt_id z).const_mul c
  have hd₂ : HasDerivAt (fun w : ℂ => Q/w) (Q * -(z^2)⁻¹) z := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hz0).const_mul Q
  have h₁ := logDeriv_comp (poch_differentiable212 Q hQ (c*z)) hd₁.differentiableAt
  change logDeriv (fun w => qPochhammerInf (c*w) Q) z =
    logDeriv (fun w => qPochhammerInf w Q) (c*z)*deriv (fun w : ℂ => c*w) z at h₁
  rw [hd₁.deriv, pochLog181 Q (c*z) hQ hc (mul_ne_zero hc0 hz0)] at h₁
  have h₂ := logDeriv_comp (poch_differentiable212 Q hQ (Q/z)) hd₂.differentiableAt
  change logDeriv (fun w => qPochhammerInf (Q/w) Q) z =
    logDeriv (fun w => qPochhammerInf w Q) (Q/z)*deriv (fun w : ℂ => Q/w) z at h₂
  rw [hd₂.deriv, pochLog181 Q (Q/z) hQ hz (div_ne_zero hQ0 hz0)] at h₂
  rw [logDeriv_mul (f := fun w => qPochhammerInf (c*w) Q)
    (g := fun w => qPochhammerInf (Q/w) Q) z
    (poch_ne181 Q (c*z) hQ hc) (poch_ne181 Q (Q/z) hQ hz)
    ((poch_differentiable212 Q hQ (c*z)).comp z hd₁.differentiableAt)
    ((poch_differentiable212 Q hQ (Q/z)).comp z hd₂.differentiableAt), h₁, h₂]
  field_simp [hc0,hz0,hQ0] <;> ring

private lemma thetaLogDisk181 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    thetaLog212 Q z = H181 Q z-H181 Q (Q/z) := by
  first | (have hsimpa_aux := pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz'; simp only [thetaLog212, thetaPair212, one_mul] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz'; simp only [thetaLog212, thetaPair212, one_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
        | exact pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz'
        | (delta thetaLog212; simpa only [thetaLog212, thetaPair212, one_mul] using pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz')
        | (delta thetaPair212; simpa only [thetaLog212, thetaPair212, one_mul] using pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz')
        | (delta one_mul; simpa only [thetaLog212, thetaPair212, one_mul] using pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz')
        | simpa only [thetaLog212, thetaPair212, one_mul] using pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz'

private lemma evNorm181 {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z)
    (h : ‖f z‖ < 1) : ∀ᶠ w in 𝓝 z, ‖f w‖ < 1 := by
  have hb : Metric.ball (0:ℂ) 1 ∈ 𝓝 (f z) :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,dist_zero_right] using h)
  have he : ∀ᶠ w in 𝓝 z, f w ∈ Metric.ball (0:ℂ) 1 := hf.tendsto hb
  simpa [Metric.mem_ball,dist_zero_right] using he

private lemma evNe181 {f : ℂ → ℂ} {z c : ℂ} (hf : ContinuousAt f z)
    (h : f z ≠ c) : ∀ᶠ w in 𝓝 z, f w ≠ c := by
  have hb : {c}ᶜ ∈ 𝓝 (f z) := isOpen_compl_singleton.mem_nhds h
  have he : ∀ᶠ w in 𝓝 z, f w ∈ ({c}ᶜ : Set ℂ) := hf.tendsto hb
  simpa using he

private lemma thetaLogDeriv_q181 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasDerivAt (thetaLog212 (q^2)) (2*D181 (q^2) q) q := by
  let Q := q^2
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hQ0 : Q ≠ 0 := pow_ne_zero _ hq0
  have hdiv : Q/q = q := by dsimp [Q]; field_simp [hq0]
  have hd : HasDerivAt (fun w : ℂ => Q/w) (-1) q := by
    have hcoef : Q * -(q^2)⁻¹ = -1 := by
      dsimp only [Q]
      field_simp [hq0]
    simpa only [div_eq_mul_inv, hcoef] using (hasDerivAt_inv hq0).const_mul Q
  have hH := Hderiv181 Q q hQ hq
  have hH' : HasDerivAt (H181 Q) (D181 Q q) (Q/q) := by rw [hdiv]; exact hH
  have hh := hH.sub (hH'.comp q hd)
  have he : thetaLog212 Q =ᶠ[𝓝 q] (fun w => H181 Q w-H181 Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id hq0,
      evNorm181 continuousAt_id hq,
      evNorm181 hd.continuousAt (by rw [hdiv]; exact hq)] with w hw hw1 hw2
    exact thetaLogDisk181 Q w hQ hQ0 hw hw1 hw2
  have hfinal : HasDerivAt (thetaLog212 Q) (2*D181 Q q) q := by
    convert hh.congr_of_eventuallyEq he using 1 <;> (try rfl) <;> ring
  exact hfinal

private lemma orbitZero181 (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (m : ℤ) :
    thetaPair212 Q (Q^m) = 0 := by
  have hh := orbit_predicate_transport212 Q 1 hQ0 one_ne_zero
    (fun w => thetaPair212 Q w = 0) (by
      intro w hw
      change thetaPair212 Q (Q*w) = 0 ↔ thetaPair212 Q w = 0
      rw [thetaPair_shift212 Q w hQ hQ0 hw]
      simp [hw]) m
  simpa only [mul_one] using hh.mpr (thetaPair_one212 Q hQ)

/-- The three nonzero half-periods; the product relation is Euler's
even/odd splitting combined with (a;Q) (-a;Q) = (a²;Q²). -/
private lemma halfPeriods181 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    thetaPair212 (q^2) (-1) ≠ 0 ∧ thetaPair212 (q^2) q ≠ 0 ∧
    thetaPair212 (q^2) (-q) ≠ 0 ∧
    thetaPair212 (q^2) (-1)*thetaPair212 (q^2) q*thetaPair212 (q^2) (-q)=2 := by
  let Q := q^2
  let P := fun w => qPochhammerInf w Q
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hQ2 : ‖Q^2‖ < 1 := by simpa using normPow_lt181 hQ 1
  have hq' : ‖-q‖ < 1 := by simpa using hq
  have hQ' : ‖-Q‖ < 1 := by simpa using hQ
  have hBq : thetaPair212 Q q = P q^2 := by
    have h : Q/q=q := by dsimp [Q]; field_simp [hq0]
    unfold thetaPair212
    rw [h]
    change P q*P q=P q^2
    ring
  have hBnq : thetaPair212 Q (-q) = P (-q)^2 := by
    have h : Q/(-q) = -q := by dsimp [Q]; field_simp [hq0]
    unfold thetaPair212
    rw [h]
    change P (-q)*P (-q)=P (-q)^2
    ring
  have hBm : thetaPair212 Q (-1) = 2*P (-Q)^2 := by
    unfold thetaPair212
    rw [poch_head212 Q (-1) hQ]
    simp only [mul_neg, mul_one, div_neg, div_one, sub_neg_eq_add]
    change (1+1)*P (-Q)*P (-Q)=2*P (-Q)^2
    ring
  have hPq : P q ≠ 0 := poch_ne181 Q q hQ hq
  have hPnq : P (-q) ≠ 0 := poch_ne181 Q (-q) hQ hq'
  have hPnQ : P (-Q) ≠ 0 := poch_ne181 Q (-Q) hQ hQ'
  have hsplit : P Q = qPochhammerInf Q (Q^2)*qPochhammerInf (Q^2) (Q^2) := by
    first | (have hsimpa_aux := qPochhammerInfinity_even_odd Q Q hQ; simp only [pow_two] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := qPochhammerInfinity_even_odd Q Q hQ; simp only [pow_two] at hsimpa_aux ⊢; exact hsimpa_aux) | exact qPochhammerInfinity_even_odd Q Q hQ | (delta pow_two; simpa only [pow_two] using qPochhammerInfinity_even_odd Q Q hQ) | simpa only [pow_two] using qPochhammerInfinity_even_odd Q Q hQ
  have hneg : P Q*P (-Q)=qPochhammerInf (Q^2) (Q^2) :=
    qPochhammerInfinity_mul_neg Q Q hQ
  have hE : qPochhammerInf (Q^2) (Q^2) ≠ 0 := poch_ne181 _ _ hQ2 hQ2
  have hunit : qPochhammerInf Q (Q^2)*P (-Q)=1 := by
    apply mul_right_cancel₀ hE
    calc
      _ = P Q*P (-Q) := by rw [hsplit]; ring
      _ = _ := by rw [hneg, one_mul]
  have hpair : P q*P (-q)=qPochhammerInf Q (Q^2) :=
    qPochhammerInfinity_mul_neg q Q hQ
  have hprod : P q*P (-q)*P (-Q)=1 := by rw [hpair,hunit]
  change thetaPair212 Q (-1) ≠ 0 ∧ thetaPair212 Q q ≠ 0 ∧
    thetaPair212 Q (-q) ≠ 0 ∧
    thetaPair212 Q (-1)*thetaPair212 Q q*thetaPair212 Q (-q)=2
  rw [hBq,hBnq,hBm]
  refine ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ hPnQ),
    pow_ne_zero _ hPq, pow_ne_zero _ hPnq, ?_⟩
  calc
    _ = 2*(P q*P (-q)*P (-Q))^2 := by ring
    _ = _ := by rw [hprod]; norm_num

/-- Gauss's product, in the normalization of the theta pair. -/
private lemma psiPair185 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    qPochhammerInf Q Q * thetaPair212 Q (-1) = 2 * psi Q := by
  have hpsi : psi Q =
      qPochhammerInf (Q^2) (Q^2) * qPochhammerInf (-Q) Q := by
    have h := RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct Q hQ
    first
    | exact h
    | simpa [psi, RNotes.PartII.Chapter01.Entry_1_6_6.psi,
        RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm,
        RNotesQseries.triangular, Nat.mul_comm] using h
  have hB : thetaPair212 Q (-1) = 2 * qPochhammerInf (-Q) Q ^ 2 := by
    unfold thetaPair212
    rw [poch_head212 Q (-1) hQ]
    simp only [mul_neg, mul_one, div_neg, div_one, sub_neg_eq_add]
    ring
  have hs : qPochhammerInf Q Q * qPochhammerInf (-Q) Q =
      qPochhammerInf (Q^2) (Q^2) :=
    qPochhammerInfinity_mul_neg Q Q hQ
  rw [hB, hpsi, ← hs]
  ring

/-- The addition identity differentiated at the reciprocal half-period.
The numerator factor B(x*y) has a simple zero at x=q, y=q⁻¹. -/
private lemma halfPeriodDerivative185 (q : ℂ) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) :
    2 * D181 (q^2) q + 2 * D181 (q^2) (-q) =
      4 * psi (q^2)^4 := by
  let Q := q^2
  let B := thetaPair212 Q
  let L := thetaLog212 Q
  let E := qPochhammerInf Q Q
  let y : ℂ := q⁻¹
  let z : ℂ := -q
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hQ0 : Q ≠ 0 := pow_ne_zero _ hq0
  have hy0 : y ≠ 0 := inv_ne_zero hq0
  have hz0 : z ≠ 0 := neg_ne_zero.mpr hq0
  have hxy : q*y = 1 := by
    dsimp only [y]
    exact mul_inv_cancel₀ hq0
  have hxz : q*z = -Q := by dsimp only [z,Q]; ring
  have hyz : y*z = -1 := by
    dsimp only [y,z]
    rw [mul_neg, inv_mul_cancel₀ hq0]
  have hxyz : q*y*z = z := by rw [hxy, one_mul]
  obtain ⟨hm,hp,hn,hprod⟩ := halfPeriods181 q hq0 hq
  change B (-1) ≠ 0 at hm
  change B q ≠ 0 at hp
  change B z ≠ 0 at hn
  change B (-1)*B q*B z = 2 at hprod
  have hBy : B y = -B q / q := by
    have h := thetaPair_reflect212 Q q⁻¹ hQ0 (inv_ne_zero hq0)
    rw [div_inv_eq_mul, thetaPair_shift212 Q q hQ hQ0 hq0] at h
    exact h.symm
  have hBnegQ : B (-Q) = B (-1) := by
    have h := thetaPair_shift212 Q (-1) hQ hQ0 (by norm_num)
    simpa only [mul_neg, mul_one, div_neg, div_one, neg_neg] using h
  have hyB : B y ≠ 0 := by
    rw [hBy]
    exact div_ne_zero (neg_ne_zero.mpr hp) hq0
  have hav (w : ℂ) (hw : B w ≠ 0) : ∀ m : ℤ, w ≠ Q^m := by
    intro m he
    apply hw
    rw [he]
    exact orbitZero181 Q hQ hQ0 m
  have hdB (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℂ B w :=
    thetaPair_differentiableAt212 Q w hQ hw
  have hda : HasDerivAt (fun x : ℂ => x*y) y q := by
    first | (have hsimpa_aux := (hasDerivAt_id q).mul_const y; simp only [one_mul] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id q).mul_const y; simp only [one_mul] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id q).mul_const y | (delta one_mul; simpa only [one_mul] using (hasDerivAt_id q).mul_const y) | simpa only [one_mul] using (hasDerivAt_id q).mul_const y
  have hdb : HasDerivAt (fun x : ℂ => x*z) z q := by
    first | (have hsimpa_aux := (hasDerivAt_id q).mul_const z; simp only [one_mul] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id q).mul_const z; simp only [one_mul] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id q).mul_const z | (delta one_mul; simpa only [one_mul] using (hasDerivAt_id q).mul_const z) | simpa only [one_mul] using (hasDerivAt_id q).mul_const z
  have hdc : HasDerivAt (fun x : ℂ => x*y*z) (y*z) q := by
    exact hda.mul_const z
  have hb : DifferentiableAt ℂ (fun x : ℂ => B (x*z)) q := by
    change DifferentiableAt ℂ (B ∘ (fun x : ℂ => x*z)) q
    exact (hdB (q*z) (mul_ne_zero hq0 hz0)).comp q hdb.differentiableAt
  have hc : DifferentiableAt ℂ (fun x : ℂ => B (x*y*z)) q := by
    change DifferentiableAt ℂ (B ∘ (fun x : ℂ => x*y*z)) q
    exact (hdB (q*y*z) (mul_ne_zero (mul_ne_zero hq0 hy0) hz0)).comp q
      hdc.differentiableAt
  let g : ℂ → ℂ := fun x =>
    E^2 * B (x*z) * B (y*z) / (B x * B y * B z * B (x*y*z))
  have hdg : DifferentiableAt ℂ g q := by
    dsimp only [g]
    exact (((differentiableAt_const (E^2)).mul hb).mul
      (differentiableAt_const (B (y*z)))).div
      ((((hdB q hq0).mul (differentiableAt_const (B y))).mul
        (differentiableAt_const (B z))).mul hc)
      (by rw [hxyz]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp hyB) hn) hn)
  have hB1 : HasDerivAt B (-E^2) 1 := by
    have h := (hdB 1 one_ne_zero).hasDerivAt
    change HasDerivAt B (deriv (thetaPair212 Q) 1) 1 at h
    rw [thetaPair_deriv_one212 Q hQ] at h
    exact h
  have hfirst : HasDerivAt (fun x : ℂ => B (x*y)) ((-E^2)*y) q := by
    have h : HasDerivAt B (-E^2) (q*y) := by rw [hxy]; exact hB1
    exact h.comp q hda
  have hzero : B (q*y) = 0 := by
    rw [hxy]
    exact thetaPair_one212 Q hQ
  have hR : HasDerivAt (fun x : ℂ => B (x*y)*g x) (((-E^2)*y)*g q) q := by
    have h := hfirst.mul hdg.hasDerivAt
    change HasDerivAt (fun x : ℂ => B (x*y)*g x)
      (((-E^2)*y)*g q+B (q*y)*deriv g q) q at h
    simpa only [hzero, zero_mul, add_zero] using h
  have hLq : HasDerivAt L (2*D181 Q q) q :=
    thetaLogDeriv_q181 q hq0 hq
  have hLz : HasDerivAt L (2*D181 Q z) z := by
    have h := thetaLogDeriv_q181 (-q) (neg_ne_zero.mpr hq0)
      (by simpa only [norm_neg] using hq)
    rw [show (-q)^2=Q by dsimp only [Q]; ring] at h
    exact h
  have hLz' : HasDerivAt L (2*D181 Q z) (q*y*z) := by rw [hxyz]; exact hLz
  have hL := (((hasDerivAt_const q (1:ℂ)).add hLq).add
    (hasDerivAt_const q (L y))).add (hasDerivAt_const q (L z))
  have hL' := hL.sub (hLz'.comp q hdc)
  have hevB : ∀ᶠ x in 𝓝 q, B (x*y*z) ≠ 0 := by
    apply evNe181 (f := fun x : ℂ => B (x*y*z)) (z := q) (c := 0) hc.continuousAt
    rw [hxyz]
    exact hn
  have he : (fun x : ℂ => B (x*y)*g x) =ᶠ[𝓝 q]
      (fun x => 1+L x+L y+L z-L (x*y*z)) := by
    filter_upwards [evNe181 continuousAt_id hq0,
      evNe181 (hdB q hq0).continuousAt hp, hevB] with x hx hxB hxyzB
    have h := theta_addition212 Q x y z hQ hQ0 hx hy0 hz0
      (hav x hxB) (hav y hyB) (hav z hn)
      (by rw [hyz]; exact hav (-1) hm) (hav (x*y*z) hxyzB)
    change 1+L x+L y+L z-L (x*y*z) =
      E^2*B (x*y)*B (x*z)*B (y*z)/(B x*B y*B z*B (x*y*z)) at h
    dsimp only [g]
    rw [h]
    ring
  have hEq := (hL'.congr_of_eventuallyEq he).deriv.symm.trans hR.deriv
  have hEq' : 2*D181 Q q + 2*D181 Q z = ((-E^2)*y)*g q := by
    change 0+2*D181 Q q+0+0-(2*D181 Q z)*(y*z) = ((-E^2)*y)*g q at hEq
    rw [hyz] at hEq
    linear_combination hEq
  have hg : g q = E^2*B (-1)^2/(B q*B y*B z^2) := by
    dsimp only [g]
    rw [hxz,hyz,hxyz,hBnegQ]
    ring
  have hsq : (B q^2*B z^2)*B (-1)^2 = 4 := by
    calc
      _ = (B (-1)*B q*B z)^2 := by ring
      _ = _ := by rw [hprod]; norm_num
  have hden : B q^2*B z^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hn)
  have hratio : ((-E^2)*y)*g q = (E*B (-1))^4/4 := by
    calc
      _ = E^4*B (-1)^2/(B q^2*B z^2) := by
        rw [hg,hBy]
        dsimp only [y]
        field_simp [hq0,hp,hn] <;> ring
      _ = _ := by
        apply (div_eq_div_iff hden (by norm_num : (4:ℂ) ≠ 0)).2
        linear_combination -(E^4*B (-1)^2)*hsq
  have hpsi : E * B (-1) = 2 * psi Q := psiPair185 Q hQ
  change 2*D181 Q q + 2*D181 Q z = 4*psi Q^4
  calc
    _ = ((-E^2)*y)*g q := hEq'
    _ = (E*B (-1))^4/4 := hratio
    _ = _ := by rw [hpsi]; ring

/-- Only even indices survive in D(Q,q)+D(Q,-q). Absolute summability
justifies the even/odd decomposition. -/
private lemma oddLambert185 (q : ℂ) (hq : ‖q‖ < 1) :
    q*(D181 (q^2) q+D181 (q^2) (-q)) =
      2*(∑' n : ℕ, ((2*n+1 : ℕ) : ℂ)*q^(2*n+1)/(1-q^(4*n+2))) := by
  let Q := q^2
  let f : ℕ → ℂ := fun n =>
    ((n+1 : ℕ) : ℂ)*q^n/(1-Q^(n+1)) +
      ((n+1 : ℕ) : ℂ)*(-q)^n/(1-Q^(n+1))
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hs₁ := Dsummable181 Q q hQ hq
  have hs₂ := Dsummable181 Q (-q) hQ hneg
  have hf : Summable f := hs₁.add hs₂
  have he : Summable (fun n : ℕ => f (2*n)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => f (2*n+1)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hsign (n : ℕ) : (-q)^(2*n) = q^(2*n) := by
    rw [pow_mul (-q) 2 n, neg_sq, ← pow_mul]
  have hzero (n : ℕ) : f (2*n+1) = 0 := by
    have hsign' : (-q)^(2*n+1) = -(q^(2*n+1)) := by
      rw [pow_succ (-q) (2*n), pow_succ q (2*n), hsign n]
      ring
    dsimp only [f]
    rw [hsign']
    ring
  have hsplit := tsum_even_add_odd (f := f) he ho
  rw [tsum_congr hzero, tsum_zero, add_zero] at hsplit
  change q*(D181 Q q+D181 Q (-q)) = _
  calc
    _ = q*(∑' n : ℕ, f n) := by
      unfold D181
      rw [← hs₁.tsum_add hs₂]
    _ = q*(∑' n : ℕ, f (2*n)) := by rw [← hsplit]
    _ = ∑' n : ℕ, q*f (2*n) := by rw [tsum_mul_left]
    _ = ∑' n : ℕ, 2*(((2*n+1 : ℕ) : ℂ)*q^(2*n+1)/(1-q^(4*n+2))) := by
      apply tsum_congr
      intro n
      dsimp only [f]
      rw [hsign n]
      have hpow : Q^(2*n+1) = q^(4*n+2) := by
        dsimp only [Q]
        rw [← pow_mul]
        congr 1
        omega
      rw [hpow, pow_succ' q (2*n)]
      ring
    _ = _ := by rw [tsum_mul_left]

/-- Entry 18.2.5: `entry05` holds for all parameters. -/
theorem entry_18_2_5 (q : ℂ) : RNotes.PartI.Chapter18.entry05 q := by
  unfold entry05
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    simp [pow_succ]
  · have hd := halfPeriodDerivative185 q hq0 hq
    have hl := oddLambert185 q hq
    linear_combination -(q/4)*hd + (1/2:ℂ)*hl

end RNotes.PartI.Chapter18.Entry_18_2_5


