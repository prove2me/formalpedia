-- Prove2me | Definitions.hex_ae.hex_49.Def_RNotes_PartI_Chapter18_Entry_18_2_1
-- name    : RNotes_PartI_Chapter18_Entry_18_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:04:46.659423+00:00
-- url     : https://prove2.me/theorems/ae495025-286b-594b-9a4e-97e162bf6436
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_1 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.1.
The statement is the proposition `RNotes.PartI.Chapter18.entry01` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_1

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

private lemma thetaLogHead181 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖Q*z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    thetaLog212 Q z = z/(1-z)+H181 Q (Q*z)-H181 Q (Q/z) := by
  let g := fun w : ℂ => qPochhammerInf (Q*w) Q * qPochhammerInf (Q/w) Q
  have hg : DifferentiableAt ℂ g z := by
    exact ((poch_differentiable212 Q hQ (Q*z)).comp z
      ((differentiableAt_const Q).mul differentiableAt_id)).mul
      ((poch_differentiable212 Q hQ (Q/z)).comp z
      ((differentiableAt_const Q).div differentiableAt_id hz0))
  have hgn : g z ≠ 0 :=
    mul_ne_zero (poch_ne181 Q (Q*z) hQ hz) (poch_ne181 Q (Q/z) hQ hz')
  have hf : HasDerivAt (fun w : ℂ => 1-w) (-1) z := by
    first | exact (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z) | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp at hsimpa_aux ⊢; exact hsimpa_aux) | (convert (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z) using 2 <;> first | rfl | (funext n; simp) | simp) | simpa using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)
  have hl : logDeriv (fun w : ℂ => 1-w) z = -1/(1-z) := by
    rw [logDeriv_apply, hf.deriv]
  have he : thetaPair212 Q = fun w => (1-w)*g w := by
    funext w
    exact thetaPair_head212 Q w hQ
  unfold thetaLog212
  rw [he, logDeriv_mul (f := fun w : ℂ => 1-w) (g := g) z
    (sub_ne_zero.mpr hz1.symm) hgn hf.differentiableAt hg, hl]
  have h := pairLogScaled181 Q Q z hQ hQ0 hQ0 hz0 hz hz'
  change -z*logDeriv g z = _ at h
  calc
    _ = z/(1-z)+(-z*logDeriv g z) := by ring
    _ = _ := by rw [h]; ring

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

private lemma thetaLogDeriv_neg181 (Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    HasDerivAt (thetaLog212 Q) (1/4+2*Q*D181 Q (-Q)) (-1) := by
  have hn : ‖-Q‖ < 1 := by simpa using hQ
  have hd₁ : HasDerivAt (fun w : ℂ => Q*w) Q (-1) := by
    first | exact (hasDerivAt_id (-1:ℂ)).const_mul Q | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id (-1:ℂ)).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id (-1:ℂ)).const_mul Q
  have hd₂ : HasDerivAt (fun w : ℂ => Q/w) (-Q) (-1) := by
    have hcoef : Q * -((-1:ℂ)^2)⁻¹ = -Q := by norm_num
    simpa only [div_eq_mul_inv,hcoef] using
      (hasDerivAt_inv (by norm_num : (-1:ℂ) ≠ 0)).const_mul Q
  have hH := Hderiv181 Q (-Q) hQ hn
  have ha : HasDerivAt (H181 Q) (D181 Q (-Q)) (Q*(-1)) := by simpa using hH
  have hb : HasDerivAt (H181 Q) (D181 Q (-Q)) (Q/(-1)) := by
    rw [show Q/(-1:ℂ) = -Q by simp [div_eq_mul_inv]]
    exact hH
  have hf : HasDerivAt (fun w : ℂ => w/(1-w)) (1/4) (-1) := by
    have h := (hasDerivAt_id (-1:ℂ)).div
      ((hasDerivAt_const (-1:ℂ) (1:ℂ)).sub (hasDerivAt_id (-1:ℂ))) (by norm_num)
    convert h using 1 <;> (try rfl) <;> norm_num
  have hh := (hf.add (ha.comp (-1) hd₁)).sub (hb.comp (-1) hd₂)
  have he : thetaLog212 Q =ᶠ[𝓝 (-1:ℂ)]
      (fun w => w/(1-w)+H181 Q (Q*w)-H181 Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id (by norm_num : (-1:ℂ) ≠ 0),
      evNe181 continuousAt_id (by norm_num : (-1:ℂ) ≠ 1),
      evNorm181 hd₁.continuousAt (by simpa using hn),
      evNorm181 hd₂.continuousAt (by simpa using hn)] with w hw hw1 hw2 hw3
    exact thetaLogHead181 Q w hQ hQ0 hw hw1 hw2 hw3
  convert hh.congr_of_eventuallyEq he using 1 <;> (try rfl) <;> ring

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
    first | exact qPochhammerInfinity_even_odd Q Q hQ | (have hsimpa_aux := qPochhammerInfinity_even_odd Q Q hQ; simp only [pow_two] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := qPochhammerInfinity_even_odd Q Q hQ; simp only [pow_two] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta pow_two; simpa only [pow_two] using qPochhammerInfinity_even_odd Q Q hQ) | simpa only [pow_two] using qPochhammerInfinity_even_odd Q Q hQ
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

private lemma phiProduct181 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    phi q = qPochhammerInf (q^2) (q^2)*thetaPair212 (q^2) (-q) := by
  have hφ : phi q = ramanujanTheta q q := by
    unfold phi ramanujanTheta
    apply tsum_congr
    intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq q q q hq0 hq0 (by ring) n,
      div_self hq0, one_zpow, one_mul]
  have hn : ‖q*q‖ < 1 := by
    rw [← pow_two]
    simpa using normPow_lt181 hq 1
  rw [hφ, ramanujanTheta_eq_thetaProduct q q hq0 hq0 hn]
  have hdiv : q^2/(-q) = -q := by field_simp [hq0]
  unfold thetaPair212 ramanujanThetaProduct
  rw [hdiv, show q*q=q^2 by ring]
  change qPochhammerInf (-q) (q^2)*qPochhammerInf (-q) (q^2)*
    qPochhammerInf (q^2) (q^2) = _
  ring

/-- Differentiate the existing theta addition identity with y=-1,z=q
at x=-1. One numerator factor vanishes simply, leaving the fourth power. -/
private lemma halfPeriodDerivative181 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1/4+2*(q^2)*D181 (q^2) (-(q^2))+2*q*D181 (q^2) q = (phi q)^4/4 := by
  let Q := q^2
  let B := thetaPair212 Q
  let L := thetaLog212 Q
  let E := qPochhammerInf Q Q
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hQ0 : Q ≠ 0 := pow_ne_zero _ hq0
  obtain ⟨hm,hp,hn,hprod⟩ := halfPeriods181 q hq0 hq
  change B (-1) ≠ 0 at hm
  change B q ≠ 0 at hp
  change B (-q) ≠ 0 at hn
  change B (-1)*B q*B (-q)=2 at hprod
  have hav (x : ℂ) (hx : B x ≠ 0) : ∀ m : ℤ, x ≠ Q^m := by
    intro m he
    apply hx
    rw [he]
    exact orbitZero181 Q hQ hQ0 m
  have hdB (x : ℂ) (hx : x ≠ 0) : DifferentiableAt ℂ B x :=
    thetaPair_differentiableAt212 Q x hQ hx
  have hneg : (-1:ℂ) ≠ 0 := by norm_num
  have hd1 : HasDerivAt (fun x : ℂ => x*q) q (-1) := by
    first | exact (hasDerivAt_id (-1:ℂ)).mul_const q | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).mul_const q; simp only [one_mul] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).mul_const q; simp only [one_mul] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta one_mul; simpa only [one_mul] using (hasDerivAt_id (-1:ℂ)).mul_const q) | simpa only [one_mul] using (hasDerivAt_id (-1:ℂ)).mul_const q
  have hd2 : HasDerivAt (fun x : ℂ => x*(-1)*q) (-q) (-1) := by
    first | exact ((hasDerivAt_id (-1:ℂ)).mul_const (-1)).mul_const q
          | (have hsimpa_aux := ((hasDerivAt_id (-1:ℂ)).mul_const (-1)).mul_const q; simp only [one_mul, neg_one_mul] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := ((hasDerivAt_id (-1:ℂ)).mul_const (-1)).mul_const q; simp only [one_mul, neg_one_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta one_mul; simpa only [one_mul, neg_one_mul] using ((hasDerivAt_id (-1:ℂ)).mul_const (-1)).mul_const q)
          | (delta neg_one_mul; simpa only [one_mul, neg_one_mul] using ((hasDerivAt_id (-1:ℂ)).mul_const (-1)).mul_const q)
          | simpa only [one_mul, neg_one_mul] using ((hasDerivAt_id (-1:ℂ)).mul_const (-1)).mul_const q
  have he2 : (-1:ℂ)*(-1)*q=q := by ring
  have he1 : (-1:ℂ)*q = -q := by ring
  let g := fun x : ℂ => E^2*B (x*q)*B (-q)/(B x*B (-1)*B q*B (x*(-1)*q))
  have ha : DifferentiableAt ℂ (fun x : ℂ => B (x*q)) (-1) := by
    change DifferentiableAt ℂ (B ∘ (fun x : ℂ => x*q)) (-1)
    exact (hdB ((-1:ℂ)*q) (mul_ne_zero hneg hq0)).comp (-1) hd1.differentiableAt
  have hb : DifferentiableAt ℂ (fun x : ℂ => B (x*(-1)*q)) (-1) := by
    change DifferentiableAt ℂ (B ∘ (fun x : ℂ => x*(-1)*q)) (-1)
    exact (hdB ((-1:ℂ)*(-1)*q) (mul_ne_zero (mul_ne_zero hneg hneg) hq0)).comp
      (-1) hd2.differentiableAt
  have hdg : DifferentiableAt ℂ g (-1) := by
    dsimp only [g]
    exact (((differentiableAt_const (E^2)).mul ha).mul (differentiableAt_const (B (-q)))).div
      ((((hdB (-1) hneg).mul (differentiableAt_const (B (-1)))).mul
        (differentiableAt_const (B q))).mul hb)
      (by rw [he2]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm hm) hp) hp)
  have hB1 : HasDerivAt B (-E^2) 1 := by
    have h := (hdB 1 one_ne_zero).hasDerivAt
    change HasDerivAt B (deriv (thetaPair212 Q) 1) 1 at h
    rw [thetaPair_deriv_one212 Q hQ] at h
    exact h
  have hBm : HasDerivAt (fun x : ℂ => B (-x)) (E^2) (-1) := by
    have h : HasDerivAt B (-E^2) (-(-1:ℂ)) := by simpa using hB1
    convert h.comp (-1) (hasDerivAt_id (-1:ℂ)).neg using 1 <;> (try rfl) <;> simp
  have hzero : B (-(-1:ℂ)) = 0 := by
    simpa only [neg_neg] using thetaPair_one212 Q hQ
  have hR : HasDerivAt (fun x : ℂ => B (-x)*g x) (E^2*g (-1)) (-1) := by
    have hmul := hBm.mul hdg.hasDerivAt
    change HasDerivAt (fun x : ℂ => B (-x)*g x)
      (E^2*g (-1)+B (-(-1:ℂ))*deriv g (-1)) (-1) at hmul
    rw [hzero, zero_mul, add_zero] at hmul
    exact hmul
  have hlm := thetaLogDeriv_neg181 Q hQ0 hQ
  have hlp : HasDerivAt L (2*D181 Q q) q := thetaLogDeriv_q181 q hq0 hq
  have hlp' : HasDerivAt L (2*D181 Q q) ((-1:ℂ)*(-1)*q) := by rw [he2]; exact hlp
  have hL := (((hasDerivAt_const (-1:ℂ) (1:ℂ)).add hlm).add
    (hasDerivAt_const (-1:ℂ) (L (-1)))).add (hasDerivAt_const (-1:ℂ) (L q))
  have hL' := hL.sub (hlp'.comp (-1) hd2)
  have hevB : ∀ᶠ x in 𝓝 (-1:ℂ), B (x*(-1)*q) ≠ 0 := by
    apply evNe181 (f := fun x : ℂ => B (x*(-1)*q))
      (z := (-1:ℂ)) (c := 0) hb.continuousAt
    rw [he2]
    exact hp
  have he : (fun x : ℂ => B (-x)*g x) =ᶠ[𝓝 (-1:ℂ)]
      (fun x => 1+L x+L (-1)+L q-L (x*(-1)*q)) := by
    filter_upwards [evNe181 continuousAt_id hneg,
      evNe181 (hdB (-1) hneg).continuousAt hm, hevB] with x hx hxB hxyzB
    have h := theta_addition212 Q x (-1) q hQ hQ0 hx hneg hq0
      (hav x hxB) (hav (-1) hm) (hav q hp)
      (by simpa only [neg_one_mul] using hav (-q) hn)
      (hav (x*(-1)*q) hxyzB)
    change 1+L x+L (-1)+L q-L (x*(-1)*q) =
      E^2*B (x*(-1))*B (x*q)*B ((-1)*q)/(B x*B (-1)*B q*B (x*(-1)*q)) at h
    have hxy : x*(-1) = -x := by ring
    have hyz : (-1:ℂ)*q = -q := by ring
    rw [hxy, hyz] at h
    dsimp only [g]
    rw [hxy, h]
    ring
  have hR' := hL'.congr_of_eventuallyEq he
  have hEq := hR'.deriv.symm.trans hR.deriv
  have hEq' : 1/4+2*Q*D181 Q (-Q)+2*q*D181 Q q=E^2*g (-1) := by
    linear_combination hEq
  have hg : g (-1) = E^2*B (-q)^2/(B (-1)^2*B q^2) := by
    dsimp only [g]
    rw [he1,he2]
    ring
  have hφ : phi q = E*B (-q) := phiProduct181 q hq0 hq
  have hsq : (B (-1)^2*B q^2)*B (-q)^2 = 4 := by
    calc
      _ = (B (-1)*B q*B (-q))^2 := by ring
      _ = _ := by rw [hprod]; norm_num
  have hratio : E^2*g (-1) = (phi q)^4/4 := by
    have hden : B (-1)^2*B q^2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hp)
    calc
      _ = E^4*B (-q)^2/(B (-1)^2*B q^2) := by rw [hg]; ring
      _ = _ := by
        rw [hφ]
        apply (div_eq_div_iff hden (by norm_num : (4:ℂ) ≠ 0)).2
        linear_combination (-E^4*B (-q)^2)*hsq
  exact hEq'.trans hratio

/-- The two differentiated geometric series combine to the printed
Lambert series; no rearrangement of a non-summable series is used. -/
private lemma combine181 (q : ℂ) (hq : ‖q‖ < 1) :
    (q^2)*D181 (q^2) (-(q^2))+q*D181 (q^2) q =
      ∑' n : ℕ, ((n+1 : ℕ) : ℂ)*q^(n+1)/(1+(-q)^(n+1)) := by
  let Q := q^2
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hnQ : ‖-Q‖ < 1 := by simpa using hQ
  have ha := (Dsummable181 Q (-Q) hQ hnQ).mul_left Q
  have hb := (Dsummable181 Q q hQ hq).mul_left q
  change Q*D181 Q (-Q)+q*D181 Q q = _
  unfold D181
  rw [← tsum_mul_left, ← tsum_mul_left, ← ha.tsum_add hb]
  apply tsum_congr
  intro n
  have h₁ : 1-Q^(n+1) ≠ 0 := den_ne181 Q hQ n
  have h₂ : 1+(-q)^(n+1) ≠ 0 := by
    intro he
    have hh : (-q)^(n+1) = -1 := by linear_combination he
    have ht := normPow_lt181 (z := -q) (by simpa using hq) n
    rw [hh] at ht
    norm_num at ht
  have hs : (-q)^(n+1) * (-q)^(n+1) = Q^(n+1) := by
    rw [← mul_pow, show (-q)*(-q)=Q by dsimp [Q]; ring]
  have hsign : Q*(-Q)^n = -(q^(n+1)*(-q)^(n+1)) := by
    rw [← mul_pow, show q*(-q) = -Q by dsimp [Q]; ring, pow_succ']
    ring
  have hqpow : q*q^n = q^(n+1) := (pow_succ' q n).symm
  calc
    _ = ((n+1 : ℕ) : ℂ)*(Q*(-Q)^n+q*q^n)/(1-Q^(n+1)) := by ring
    _ = ((n+1 : ℕ) : ℂ)*q^(n+1)*(1-(-q)^(n+1))/(1-Q^(n+1)) := by
      rw [hsign,hqpow]
      ring
    _ = _ := by
      apply (div_eq_div_iff h₁ h₂).2
      linear_combination -(((n+1 : ℕ) : ℂ)*q^(n+1))*hs

/-- Entry 18.2.1: `entry01` holds for all parameters. -/
theorem entry_18_2_1 (q : ℂ) : RNotes.PartI.Chapter18.entry01 q := by
  unfold entry01
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    have hφ : phi 0 = 1 := by
      unfold phi
      rw [tsum_eq_single (0:ℤ)]
      · norm_num
      · intro n hn
        simp [zero_zpow, pow_ne_zero 2 hn]
    rw [hφ]
    simp [pow_succ]
  · have h := halfPeriodDerivative181 q hq0 hq
    have hc := combine181 q hq
    linear_combination -4*h + 8*hc

end RNotes.PartI.Chapter18.Entry_18_2_1


