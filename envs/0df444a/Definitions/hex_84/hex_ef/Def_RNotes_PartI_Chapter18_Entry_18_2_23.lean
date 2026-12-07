-- Prove2me | Definitions.hex_84.hex_ef.Def_RNotes_PartI_Chapter18_Entry_18_2_23
-- name    : RNotes_PartI_Chapter18_Entry_18_2_23
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T14:56:50.368454+00:00
-- url     : https://prove2.me/theorems/84ef6c5d-bb50-50ef-b244-499bb961df24
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_23
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_23` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 45 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_23 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.23

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.23.
The statement is the proposition `RNotes.PartI.Chapter18.entry23` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_23

open RNotes RNotes.PartI.Chapter18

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
    first | exact (hasDerivAt_id z).const_mul c | (have hsimpa_aux := (hasDerivAt_id z).const_mul c; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul c; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul c) | simpa only [mul_one] using (hasDerivAt_id z).const_mul c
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
  first | exact pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz'
        | (have hsimpa_aux := pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz'; simp only [thetaLog212, thetaPair212, one_mul] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := pairLogScaled181 Q 1 z hQ hQ0 one_ne_zero hz0 (by simpa using hz) hz'; simp only [thetaLog212, thetaPair212, one_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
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

private lemma orbitZero181 (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (m : ℤ) :
    thetaPair212 Q (Q^m) = 0 := by
  have hh := orbit_predicate_transport212 Q 1 hQ0 one_ne_zero
    (fun w => thetaPair212 Q w = 0) (by
      intro w hw
      change thetaPair212 Q (Q*w) = 0 ↔ thetaPair212 Q w = 0
      rw [thetaPair_shift212 Q w hQ hQ0 hw]
      simp [hw]) m
  simpa only [mul_one] using hh.mpr (thetaPair_one212 Q hQ)

private noncomputable def W (k : ℕ) (Q z : ℂ) : ℂ :=
  ∑' n : ℕ, (((n+1 : ℕ) : ℂ)^k * z^(n+1)/(1-Q^(n+1)))

private noncomputable def K (Q z : ℂ) : ℂ :=
  z * deriv (thetaLog212 Q) z

private lemma W1_eq (Q z : ℂ) : W 1 Q z = z * D181 Q z := by
  unfold W D181
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_one, pow_succ]
  ring

private lemma inverseDerivative (Q z : ℂ) (hz0 : z ≠ 0) :
    HasDerivAt (fun w : ℂ => Q/w) (-(Q/z^2)) z := by
  convert (hasDerivAt_inv hz0).const_mul Q using 1 <;> (try rfl) <;>
    simp [div_eq_mul_inv, mul_neg]

private lemma Ldisk (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    HasDerivAt (thetaLog212 Q)
      (D181 Q z + Q/z^2*D181 Q (Q/z)) z := by
  have hd := inverseDerivative Q z hz0
  have hh := (Hderiv181 Q z hQ hz).sub
    ((Hderiv181 Q (Q/z) hQ hz').comp z hd)
  have he : thetaLog212 Q =ᶠ[𝓝 z] (fun w => H181 Q w-H181 Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id hz0, evNorm181 continuousAt_id hz,
      evNorm181 hd.continuousAt hz'] with w hw hw1 hw2
    exact thetaLogDisk181 Q w hQ hQ0 hw hw1 hw2
  convert hh.congr_of_eventuallyEq he using 1 <;> (try rfl) <;> ring

private lemma Kdisk (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    K Q z = W 1 Q z + W 1 Q (Q/z) := by
  rw [K, (Ldisk Q z hQ hQ0 hz0 hz hz').deriv, W1_eq, W1_eq]
  field_simp [hz0] <;> ring

private lemma pairInv (Q a : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (ha0 : a ≠ 0) :
    thetaPair212 Q a⁻¹ = -thetaPair212 Q a/a := by
  have h := thetaPair_reflect212 Q a⁻¹ hQ0 (inv_ne_zero ha0)
  rw [div_inv_eq_mul, thetaPair_shift212 Q a hQ hQ0 ha0] at h
  exact h.symm

private lemma avoidOrbit (Q a : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (ha : thetaPair212 Q a ≠ 0) : ∀ m : ℤ, a ≠ Q^m := by
  intro m hm
  apply ha
  rw [hm, orbitZero181 Q hQ hQ0 m]

/-- The differentiated theta addition identity, at the cancelling pair
a⁻¹,a.  No differentiability of a quotient at a pole is used. -/
private lemma Kdiff (Q a z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (ha0 : a ≠ 0) (hz0 : z ≠ 0)
    (ha : thetaPair212 Q a ≠ 0) (hz : thetaPair212 Q z ≠ 0)
    (haz : thetaPair212 Q (a*z) ≠ 0)
    (hla : DifferentiableAt ℂ (thetaLog212 Q) a)
    (hlz : DifferentiableAt ℂ (thetaLog212 Q) z) :
    K Q a-K Q z =
      -(qPochhammerInf Q Q)^4*thetaPair212 Q (a⁻¹*z)*thetaPair212 Q (a*z)/
        (thetaPair212 Q a⁻¹*thetaPair212 Q a*(thetaPair212 Q z)^2) := by
  let B := thetaPair212 Q
  let L := thetaLog212 Q
  let E := qPochhammerInf Q Q
  have hai : a⁻¹ ≠ 0 := inv_ne_zero ha0
  have hbi : B a⁻¹ ≠ 0 := by
    rw [show B a⁻¹ = -B a/a from pairInv Q a hQ hQ0 ha0]
    exact div_ne_zero (neg_ne_zero.mpr ha) ha0
  have hia : a⁻¹*a = 1 := inv_mul_cancel₀ ha0
  have hiaz : a⁻¹*a*z = z := by rw [hia,one_mul]
  have hb (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℂ B w :=
    thetaPair_differentiableAt212 Q w hQ hw
  have hd1 : HasDerivAt (fun t : ℂ => a⁻¹*t) a⁻¹ a := by
    first | exact (hasDerivAt_id a).const_mul a⁻¹ | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹) | simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹
  have hd2 : HasDerivAt (fun t : ℂ => t*z) z a := by
    first | exact (hasDerivAt_id a).mul_const z | (have hsimpa_aux := (hasDerivAt_id a).mul_const z; simp only [one_mul] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).mul_const z; simp only [one_mul] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta one_mul; simpa only [one_mul] using (hasDerivAt_id a).mul_const z) | simpa only [one_mul] using (hasDerivAt_id a).mul_const z
  have hd3 : HasDerivAt (fun t : ℂ => a⁻¹*t*z) (a⁻¹*z) a := hd1.mul_const z
  have hb1 : HasDerivAt B (-E^2) 1 := by
    have h := (hb 1 one_ne_zero).hasDerivAt
    change HasDerivAt B (deriv (thetaPair212 Q) 1) 1 at h
    rw [thetaPair_deriv_one212 Q hQ] at h
    exact h
  have hb1' : HasDerivAt B (-E^2) (a⁻¹*a) := by rw [hia]; exact hb1
  have hdB := hb1'.comp a hd1
  have hg2 := (hb (a*z) (mul_ne_zero ha0 hz0)).comp a hd2.differentiableAt
  have hg3 := (hb (a⁻¹*a*z) (mul_ne_zero (mul_ne_zero hai ha0) hz0)).comp a hd3.differentiableAt
  let g := fun t : ℂ => E^2*B (a⁻¹*z)*B (t*z)/
    (B a⁻¹*B t*B z*B (a⁻¹*t*z))
  have hg : DifferentiableAt ℂ g a := by
    dsimp only [g]
    exact ((differentiableAt_const (E^2*B (a⁻¹*z))).mul hg2).div
      ((((differentiableAt_const (B a⁻¹)).mul (hb a ha0)).mul
        (differentiableAt_const (B z))).mul hg3)
      (by rw [hiaz]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hbi ha) hz) hz)
  have hR : HasDerivAt (fun t : ℂ => B (a⁻¹*t)*g t) ((-E^2*a⁻¹)*g a) a := by
    have h := hdB.mul hg.hasDerivAt
    change HasDerivAt (fun t : ℂ => B (a⁻¹*t)*g t)
      ((-E^2*a⁻¹)*g a + B (a⁻¹*a)*deriv g a) a at h
    rw [hia, show B 1 = 0 from thetaPair_one212 Q hQ, zero_mul, add_zero] at h
    exact h
  have hlz' : HasDerivAt L (deriv L z) (a⁻¹*a*z) := by
    rw [hiaz]
    exact hlz.hasDerivAt
  have hL := (((hasDerivAt_const a (1+L a⁻¹)).add hla.hasDerivAt).add
    (hasDerivAt_const a (L z))).sub (hlz'.comp a hd3)
  have hev2 : ∀ᶠ t in 𝓝 a, B (t*z) ≠ 0 :=
    evNe181 hg2.continuousAt haz
  have hev3 : ∀ᶠ t in 𝓝 a, B (a⁻¹*t*z) ≠ 0 :=
    evNe181 hg3.continuousAt (by rw [hiaz]; exact hz)
  have he : (fun t : ℂ => B (a⁻¹*t)*g t) =ᶠ[𝓝 a]
      (fun t => 1+L a⁻¹+L t+L z-L (a⁻¹*t*z)) := by
    filter_upwards [evNe181 continuousAt_id ha0,
      evNe181 (hb a ha0).continuousAt ha, hev2, hev3] with t ht hbt hbtz hbitz
    have hh := theta_addition212 Q a⁻¹ t z hQ hQ0 hai ht hz0
      (avoidOrbit Q _ hQ hQ0 hbi) (avoidOrbit Q _ hQ hQ0 hbt)
      (avoidOrbit Q _ hQ hQ0 hz) (avoidOrbit Q _ hQ hQ0 hbtz)
      (avoidOrbit Q _ hQ hQ0 hbitz)
    change 1+L a⁻¹+L t+L z-L (a⁻¹*t*z) =
      E^2*B (a⁻¹*t)*B (a⁻¹*z)*B (t*z)/
        (B a⁻¹*B t*B z*B (a⁻¹*t*z)) at hh
    rw [hh]
    dsimp only [g]
    ring
  have hh := (hL.congr_of_eventuallyEq he).deriv.symm.trans hR.deriv
  have hh' : deriv L a-deriv L z*(a⁻¹*z) = (-E^2*a⁻¹)*g a := by
    linear_combination hh
  change a*deriv L a-z*deriv L z =
    -E^4*B (a⁻¹*z)*B (a*z)/(B a⁻¹*B a*(B z)^2)
  have hga : g a = E^2*B (a⁻¹*z)*B (a*z)/(B a⁻¹*B a*(B z)^2) := by
    dsimp only [g]
    rw [hiaz]
    ring
  calc
    _ = a*(deriv L a-deriv L z*(a⁻¹*z)) := by
      field_simp [ha0] <;> ring
    _ = _ := by
      rw [hh', hga]
      calc
        _ = (a*a⁻¹)*(-E^4*B (a⁻¹*z)*B (a*z)/(B a⁻¹*B a*(B z)^2)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ ha0, one_mul]

private def modFiveEquiv : (Fin 5 × ℕ) ≃ ℕ where
  toFun p := p.1.val + 5*p.2
  invFun n := (⟨n%5,Nat.mod_lt _ (by decide)⟩,n/5)
  left_inv := by
    rintro ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (i.val+5*n)%5 = i.val
      omega
    · change (i.val+5*n)/5 = n
      omega
  right_inv := by
    intro n
    change n%5+5*(n/5) = n
    omega

private lemma tsum_modFive (f : ℕ → ℂ) (hf : Summable f) :
    (∑' n : ℕ, f n) =
      ∑ i : Fin 5, ∑' j : ℕ, f (i.val+5*j) := by
  have hs : Summable (fun p : Fin 5 × ℕ => f (p.1.val+5*p.2)) :=
    modFiveEquiv.summable_iff.mpr hf
  calc
    _ = ∑' p : Fin 5 × ℕ, f (p.1.val+5*p.2) :=
      (modFiveEquiv.tsum_eq f).symm
    _ = _ := by rw [hs.tsum_prod,tsum_fintype]

private theorem qp_split5 (a Q : ℂ) (hQ : ‖Q‖ < 1) :
    qPochhammerInfinity a Q = ∏ i : Fin 5, qPochhammerInfinity (a*Q^i.val) (Q^5) := by
  let f := qPochhammerFactor a Q
  have hm : Multipliable (fun x : Fin 5 × ℕ => f (modFiveEquiv x)) :=
    (modFiveEquiv.multipliable_iff (f := f)).mpr (qPochhammer_converges a Q hQ).multipliable
  have hrow (i : Fin 5) :
      (fun n : ℕ => f (modFiveEquiv (i,n))) =
        qPochhammerFactor (a*Q^i.val) (Q^5) := by
    funext n
    simp only [f,modFiveEquiv,Equiv.coe_fn_mk,qPochhammerFactor,pow_add,pow_mul]
    ring
  have hQ5 := (normPow_lt181 hQ 4)
  have hrows (i : Fin 5) : Multipliable (fun n : ℕ => f (modFiveEquiv (i,n))) := by
    rw [hrow]
    exact (qPochhammer_converges _ _ hQ5).multipliable
  calc
    qPochhammerInfinity a Q = ∏' x : Fin 5 × ℕ, f (modFiveEquiv x) :=
      (modFiveEquiv.tprod_eq f).symm
    _ = ∏' i : Fin 5, ∏' n : ℕ, f (modFiveEquiv (i,n)) :=
      hm.tprod_prod' hrows
    _ = ∏' i : Fin 5, qPochhammerInfinity (a*Q^i.val) (Q^5) := by
      apply tprod_congr
      intro i
      rw [hrow]
      rfl
    _ = _ := by rw [tprod_fintype]



/- The two summation orders of a weighted geometric kernel. -/
private noncomputable def rowTerm (q : ℂ) (r n : ℕ) : ℂ :=
  q^(5*n+r)/(1-q^(5*n+r))^2

private noncomputable def colTerm (q : ℂ) (r m : ℕ) : ℂ :=
  ((m+1 : ℕ) : ℂ)*(q^r)^(m+1)/(1-(q^5)^(m+1))

private noncomputable def lane (q : ℂ) (r : ℕ) (p : ℕ × ℕ) : ℂ :=
  ((p.2+1 : ℕ) : ℂ)*q^((5*p.1+r)*(p.2+1))

private lemma lane_summable (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) (hr : 0 < r) :
    Summable (lane q r) := by
  have hg : Summable (fun n : ℕ => ‖q‖^n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hw : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)*‖q‖^n) := by
    simpa only [Nat.choose_one_right] using
      (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
        (r := ‖q‖) (by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg q)] using hq)).summable
  have hb : Summable (fun p : ℕ × ℕ => ‖q‖^p.1*
      (((p.2+1 : ℕ) : ℝ)*‖q‖^p.2)) :=
    hg.mul_of_nonneg hw (fun _ => by positivity) (fun _ => by positivity)
  apply hb.of_norm_bounded
  intro p
  have he : p.1+p.2 ≤ (5*p.1+r)*(p.2+1) := by
    calc
      _ ≤ (p.1+1)*(p.2+1) := by
        rw [Nat.add_mul,Nat.mul_add,one_mul,mul_one]
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [lane,norm_mul,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ ((p.2+1 : ℕ) : ℝ)*‖q‖^(p.1+p.2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq.le he)
        (by positivity)
    _ = _ := by rw [pow_add]; ring

private lemma lane_row (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) (hr : 0 < r) (n : ℕ) :
    (∑' m : ℕ, lane q r (n,m)) = rowTerm q r n := by
  let x := q^(5*n+r)
  have hx : ‖x‖<1 := by
    dsimp [x]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hh : HasSum (fun m : ℕ => ((m+1 : ℕ) : ℂ)*x^m) (1/(1-x)^2) := by
    simpa only [Nat.choose_one_right] using
      (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℂ) 1 hx)
  calc
    _ = ∑' m : ℕ, x*(((m+1 : ℕ) : ℂ)*x^m) := by
      apply tsum_congr
      intro m
      change ((m+1 : ℕ) : ℂ)*q^((5*n+r)*(m+1)) =
        x*(((m+1 : ℕ) : ℂ)*x^m)
      rw [pow_mul,pow_succ]
      dsimp only [x]
      ring
    _ = _ := by
      rw [tsum_mul_left,hh.tsum_eq]
      change x*(1/(1-x)^2)=x/(1-x)^2
      ring

private lemma lane_col (q : ℂ) (hq : ‖q‖ < 1) (r m : ℕ) :
    (∑' n : ℕ, lane q r (n,m)) = colTerm q r m := by
  have hq5 : ‖q^5‖<1 := normPow_lt181 hq 4
  have hx : ‖(q^5)^(m+1)‖<1 := normPow_lt181 hq5 m
  calc
    _ = ∑' n : ℕ, (((m+1 : ℕ) : ℂ)*(q^r)^(m+1))*((q^5)^(m+1))^n := by
      apply tsum_congr
      intro n
      have he : q^((5*n+r)*(m+1)) =
          (q^r)^(m+1)*((q^5)^(m+1))^n := by
        simp only [← pow_mul,← pow_add]
        congr 1
        ring
      change ((m+1 : ℕ) : ℂ)*q^((5*n+r)*(m+1)) = _
      rw [he]
      ring
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_norm_lt_one hx]
      unfold colTerm
      ring

private noncomputable def R (q : ℂ) (r : ℕ) : ℂ :=
  ∑' n : ℕ, rowTerm q r n

private lemma lane_value (q : ℂ) (hq : ‖q‖ < 1) (r : ℕ) (hr : 0 < r) :
    R q r = W 1 (q^5) (q^r) := by
  have hs := lane_summable q hq r hr
  calc
    R q r = ∑' n : ℕ, ∑' m : ℕ, lane q r (n,m) :=
      tsum_congr fun n => (lane_row q hq r hr n).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, lane q r (n,m) :=
      (Summable.tsum_comm (f := fun n m => lane q r (n,m)) hs).symm
    _ = ∑' m : ℕ, colTerm q r m := tsum_congr (lane_col q hq r)
    _ = _ := by simp only [W,colTerm,pow_one]

private lemma chi_bound (n : ℕ) : ‖(chi5 n : ℂ)‖ ≤ 1 := by
  unfold chi5
  split_ifs <;> norm_num

private noncomputable def charTerm (q : ℂ) (n : ℕ) : ℂ :=
  (chi5 (n+1) : ℂ)*q^(n+1)/(1-q^(n+1))^2

private lemma char_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (charTerm q) := by
  have hg := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have hb : Summable (fun n : ℕ => ‖q‖^(n+1)/(1-‖q‖)^2) := by
    simpa only [div_eq_mul_inv] using hg.mul_right ((1-‖q‖)^2)⁻¹
  apply hb.of_norm_bounded
  intro n
  have hpos : 0 < 1-‖q‖ := sub_pos.mpr hq
  have hden : (1-‖q‖)^2 ≤ ‖1-q^(n+1)‖^2 :=
    pow_le_pow_left₀ hpos.le (denLower181 q hq n) 2
  rw [charTerm,norm_div,norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ ‖q‖^(n+1)/‖1-q^(n+1)‖^2 :=
      div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) (chi_bound (n+1))) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma char_lanes (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, charTerm q n) = R q 1+R q 4-R q 2-R q 3 := by
  have hrow (i : Fin 5) :
      (∑' n : ℕ, charTerm q (i.val+5*n)) =
      (chi5 (i.val+1) : ℂ)*R q (i.val+1) := by
    unfold R
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hc : chi5 (i.val+5*n+1)=chi5 (i.val+1) := by
      unfold chi5
      rw [show (i.val+5*n+1)%5=(i.val+1)%5 by omega]
    unfold charTerm rowTerm
    rw [hc,show i.val+5*n+1=5*n+(i.val+1) by omega,mul_div_assoc]
  rw [tsum_modFive _ (char_summable q hq)]
  simp_rw [hrow]
  norm_num [Fin.sum_univ_succ,chi5] <;> ring

/- The product side of the differentiated theta addition identity. -/
private lemma euler_split (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q =
      qPochhammerInfinity q (q^5)*qPochhammerInfinity (q^2) (q^5)*
      qPochhammerInfinity (q^3) (q^5)*qPochhammerInfinity (q^4) (q^5)*
      qPochhammerInfinity (q^5) (q^5) := by
  rw [qp_split5 q q hq]
  simp only [← pow_succ']
  norm_num [Fin.prod_univ_succ] <;> ring

private lemma quintic_theta (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    K (q^5) q-K (q^5) (q^2)=q*fMinus (q^5)^5/fMinus q := by
  let Q := q^5
  let B := thetaPair212 Q
  let E := qPochhammerInf Q Q
  have hQ : ‖Q‖<1 := normPow_lt181 hq 4
  have hQ0 : Q≠0 := pow_ne_zero _ hq0
  have hq2 : ‖q^2‖<1 := normPow_lt181 hq 1
  have hq3 : ‖q^3‖<1 := normPow_lt181 hq 2
  have hq4 : ‖q^4‖<1 := normPow_lt181 hq 3
  have hq20 : q^2≠0 := pow_ne_zero _ hq0
  have h4 : Q/q=q^4 := by
    apply (div_eq_iff hq0).2
    dsimp only [Q]
    ring
  have h3 : Q/q^2=q^3 := by
    apply (div_eq_iff hq20).2
    dsimp only [Q]
    ring
  have hBq : B q≠0 := by
    change qPochhammerInf q Q*qPochhammerInf (Q/q) Q≠0
    rw [h4]
    exact mul_ne_zero (poch_ne181 Q q hQ hq) (poch_ne181 Q (q^4) hQ hq4)
  have hB2 : B (q^2)≠0 := by
    change qPochhammerInf (q^2) Q*qPochhammerInf (Q/q^2) Q≠0
    rw [h3]
    exact mul_ne_zero (poch_ne181 Q (q^2) hQ hq2) (poch_ne181 Q (q^3) hQ hq3)
  have hB3 : B (q^3)=B (q^2) := by
    have h := thetaPair_reflect212 Q (q^2) hQ0 hq20
    rw [h3] at h
    exact h
  have hE : E≠0 := poch_ne181 Q Q hQ hQ
  have hL1 := Ldisk Q q hQ hQ0 hq0 hq (by rw [h4]; exact hq4)
  have hL2 := Ldisk Q (q^2) hQ hQ0 hq20 hq2 (by rw [h3]; exact hq3)
  have hd := Kdiff Q q (q^2) hQ hQ0 hq0 hq20 hBq hB2
    (by
      rw [show q*q^2=q^3 by ring]
      change B (q^3) ≠ 0
      rw [hB3]
      exact hB2)
    hL1.differentiableAt hL2.differentiableAt
  change K Q q-K Q (q^2) =
    -E^4*B (q⁻¹*q^2)*B (q*q^2)/(B q⁻¹*B q*(B (q^2))^2) at hd
  have hi : q⁻¹*q^2=q := by field_simp [hq0]
  rw [hi,show q*q^2=q^3 by ring,hB3,
    show B q⁻¹= -B q/q from pairInv Q q hQ hQ0 hq0] at hd
  have hk : K Q q-K Q (q^2)=q*E^4/(B q*B (q^2)) := by
    rw [hd]
    field_simp [hq0,hBq,hB2] <;> ring
  have hp : fMinus q=E*B q*B (q^2) := by
    change qPochhammerInfinity q q =
      qPochhammerInfinity Q Q*
        (qPochhammerInfinity q Q*qPochhammerInfinity (Q/q) Q)*
        (qPochhammerInfinity (q^2) Q*qPochhammerInfinity (Q/q^2) Q)
    rw [h4,h3,euler_split q hq]
    change qPochhammerInfinity q Q*qPochhammerInfinity (q^2) Q*
      qPochhammerInfinity (q^3) Q*qPochhammerInfinity (q^4) Q*
      qPochhammerInfinity Q Q = _
    ring
  change K Q q-K Q (q^2)=q*E^5/fMinus q
  rw [hk,hp]
  field_simp [hE,hBq,hB2] <;> ring

private lemma quintic_lambert (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    K (q^5) q-K (q^5) (q^2)=R q 1+R q 4-R q 2-R q 3 := by
  let Q := q^5
  have hQ : ‖Q‖<1 := normPow_lt181 hq 4
  have hQ0 : Q≠0 := pow_ne_zero _ hq0
  have hq2 : ‖q^2‖<1 := normPow_lt181 hq 1
  have hq3 : ‖q^3‖<1 := normPow_lt181 hq 2
  have hq4 : ‖q^4‖<1 := normPow_lt181 hq 3
  have hq20 : q^2≠0 := pow_ne_zero _ hq0
  have h4 : Q/q=q^4 := by
    apply (div_eq_iff hq0).2
    dsimp only [Q]
    ring
  have h3 : Q/q^2=q^3 := by
    apply (div_eq_iff hq20).2
    dsimp only [Q]
    ring
  change K Q q-K Q (q^2)=_
  rw [Kdisk Q q hQ hQ0 hq0 hq (by rw [h4]; exact hq4),
    Kdisk Q (q^2) hQ hQ0 hq20 hq2 (by rw [h3]; exact hq3),h4,h3]
  have h1 := lane_value q hq 1 (by decide)
  rw [pow_one] at h1
  change R q 1=W 1 Q q at h1
  have h2 : R q 2=W 1 Q (q^2) := lane_value q hq 2 (by decide)
  have h3' : R q 3=W 1 Q (q^3) := lane_value q hq 3 (by decide)
  have h4' : R q 4=W 1 Q (q^4) := lane_value q hq 4 (by decide)
  rw [← h1,← h2,← h3',← h4']
  ring


/-- Entry 18.2.23: `entry23` holds for all parameters. -/
theorem entry_18_2_23 (q : ℂ) : RNotes.PartI.Chapter18.entry23 q := by
  unfold entry23
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    simp [pow_succ]
  · have hp := quintic_theta q hq hq0
    have hs := quintic_lambert q hq hq0
    have hc := char_lanes q hq
    change q*fMinus (q^5)^5/fMinus q = ∑' n : ℕ, charTerm q n
    exact hp.symm.trans (hs.trans hc.symm)

end RNotes.PartI.Chapter18.Entry_18_2_23


