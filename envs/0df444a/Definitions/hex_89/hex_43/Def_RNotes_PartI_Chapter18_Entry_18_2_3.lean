-- Prove2me | Definitions.hex_89.hex_43.Def_RNotes_PartI_Chapter18_Entry_18_2_3
-- name    : RNotes_PartI_Chapter18_Entry_18_2_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T14:56:49.648411+00:00
-- url     : https://prove2.me/theorems/89430a75-e030-5514-86b9-0c552bd001d5
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_3
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 53 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_3 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.3.
The statement is the proposition `RNotes.PartI.Chapter18.entry03` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_3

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
    first | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z) | (convert (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z) using 2 <;> first | rfl | (funext n; simp) | simp) | simpa using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)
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

private lemma thetaLogDeriv_neg181 (Q : ℂ) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1) :
    HasDerivAt (thetaLog212 Q) (1/4+2*Q*D181 Q (-Q)) (-1) := by
  have hn : ‖-Q‖ < 1 := by simpa using hQ
  have hd₁ : HasDerivAt (fun w : ℂ => Q*w) Q (-1) := by
    first | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id (-1:ℂ)).const_mul Q | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id (-1:ℂ)).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id (-1:ℂ)).const_mul Q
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

/- Weighted Lambert series. The use of n+1 avoids any zero denominator. -/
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

private lemma squareMajor (Q : ℂ) (hQ : ‖Q‖ < 1) (r : ℝ)
    (hr0 : 0 < r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^2*r^n/(1-‖Q‖)) := by
  have hg : Summable (fun n : ℕ => (n : ℝ)^2*r^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr)
  have hs := hg.comp_injective (show Function.Injective (fun n : ℕ => n+1) from
    fun _ _ h => Nat.add_right_cancel h)
  apply (hs.mul_right (r⁻¹*(1-‖Q‖)⁻¹)).congr
  intro n
  change ((n+1 : ℕ) : ℝ)^2*r^(n+1)*(r⁻¹*(1-‖Q‖)⁻¹) = _
  rw [pow_succ]
  field_simp [ne_of_gt hr0, ne_of_gt (sub_pos.mpr hQ)] <;> ring

private lemma squareBound (Q z : ℂ) (hQ : ‖Q‖ < 1) {r : ℝ}
    (hzr : ‖z‖ ≤ r) (n : ℕ) :
    ‖((n+1 : ℕ) : ℂ)^2*z^n/(1-Q^(n+1))‖ ≤
      ((n+1 : ℕ) : ℝ)^2*r^n/(1-‖Q‖) := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)^2*‖z‖^n/(1-‖Q‖) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) (denLower181 Q hQ n)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr _) (by positivity))
      (sub_nonneg.mpr hQ.le)

private lemma W1deriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (W 1 Q) (W 2 Q z/z) z := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hm : z ∈ Metric.ball (0:ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hzr
  have hzero : (0:ℂ) ∈ Metric.ball (0:ℂ) r := Metric.mem_ball_self hr0
  have hd : HasDerivAt
      (fun w : ℂ => ∑' n : ℕ, ((n+1 : ℕ) : ℂ)*w^(n+1)/(1-Q^(n+1)))
      (∑' n : ℕ, ((n+1 : ℕ) : ℂ)^2*z^n/(1-Q^(n+1))) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (w : ℂ) => ((n+1 : ℕ) : ℂ)*w^(n+1)/(1-Q^(n+1)))
      (g' := fun (n : ℕ) (w : ℂ) => ((n+1 : ℕ) : ℂ)^2*w^n/(1-Q^(n+1)))
      (u := fun n : ℕ => ((n+1 : ℕ) : ℝ)^2*r^n/(1-‖Q‖))
      (t := Metric.ball (0:ℂ) r) (y₀ := (0:ℂ)) (y := z)
      (squareMajor Q hQ r hr0 hr) Metric.isOpen_ball
      (convex_ball (0:ℂ) r).isPreconnected ?_ ?_ hzero ?_ hm
    · intro n w _
      have h := ((hasDerivAt_pow (n+1) w).const_mul ((n+1 : ℕ) : ℂ)).div_const
        (1-Q^(n+1))
      convert h using 1 <;> (try rfl) <;> simp [pow_two, mul_assoc]
    · intro n w hw
      have hw' : ‖w‖ < r := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      exact squareBound Q w hQ hw'.le n
    · simp [pow_succ]
  have he : W 2 Q z/z = ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^2*z^n/(1-Q^(n+1)) := by
    apply (div_eq_iff hz0).2
    rw [← tsum_mul_right]
    unfold W
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  rw [he]
  have hW : W 1 Q = (fun w : ℂ =>
      ∑' n : ℕ, ((n+1 : ℕ) : ℂ)*w^(n+1)/(1-Q^(n+1))) := by
    funext w
    unfold W
    simp only [pow_one]
  rw [hW]
  exact hd

private lemma inverseDerivative (Q z : ℂ) (hz0 : z ≠ 0) :
    HasDerivAt (fun w : ℂ => Q/w) (-(Q/z^2)) z := by
  convert (hasDerivAt_inv hz0).const_mul Q using 1 <;> (try rfl) <;>
    simp [div_eq_mul_inv, mul_neg]

private lemma Lhead (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖Q*z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    HasDerivAt (thetaLog212 Q)
      (1/(1-z)^2 + Q*D181 Q (Q*z) + Q/z^2*D181 Q (Q/z)) z := by
  have hd := inverseDerivative Q z hz0
  have hc : HasDerivAt (fun w : ℂ => Q*w) Q z := by
    first | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id z).const_mul Q | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
  have hh : HasDerivAt (fun w : ℂ => w/(1-w)) (1/(1-z)^2) z := by
    have h := (hasDerivAt_id z).div
      ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)) (sub_ne_zero.mpr hz1.symm)
    change HasDerivAt (fun w : ℂ => w/(1-w))
      ((1*(1-z)-z*(0-1))/(1-z)^2) z at h
    convert h using 1 <;> ring
  have h := (hh.add ((Hderiv181 Q (Q*z) hQ hz).comp z hc)).sub
    ((Hderiv181 Q (Q/z) hQ hz').comp z hd)
  have he : thetaLog212 Q =ᶠ[𝓝 z]
      (fun w => w/(1-w)+H181 Q (Q*w)-H181 Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id hz0, evNe181 continuousAt_id hz1,
      evNorm181 hc.continuousAt hz, evNorm181 hd.continuousAt hz'] with w hw hw1 hw2 hw3
    exact thetaLogHead181 Q w hQ hQ0 hw hw1 hw2 hw3
  convert h.congr_of_eventuallyEq he using 1 <;> (try rfl) <;> ring

private lemma Khead (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖Q*z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    K Q z = z/(1-z)^2+W 1 Q (Q*z)+W 1 Q (Q/z) := by
  rw [K, (Lhead Q z hQ hQ0 hz0 hz1 hz hz').deriv, W1_eq, W1_eq]
  field_simp [hz0, sub_ne_zero.mpr hz1.symm] <;> ring

private lemma KheadDeriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖Q*z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    HasDerivAt (K Q)
      ((1+z)/(1-z)^3+(W 2 Q (Q*z)-W 2 Q (Q/z))/z) z := by
  have hd := inverseDerivative Q z hz0
  have hc : HasDerivAt (fun w : ℂ => Q*w) Q z := by
    first | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id z).const_mul Q | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
  have hh : HasDerivAt (fun w : ℂ => w/(1-w)^2) ((1+z)/(1-z)^3) z := by
    have h := (hasDerivAt_id z).div
      (((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)).pow 2)
      (pow_ne_zero _ (sub_ne_zero.mpr hz1.symm))
    change HasDerivAt (fun w : ℂ => w/(1-w)^2)
      ((1*(1-z)^2-z*((2:ℂ)*(1-z)^1*(0-1)))/((1-z)^2)^2) z at h
    convert h using 1 <;> (try rfl) <;> field_simp [sub_ne_zero.mpr hz1.symm] <;> ring
  have h := (hh.add ((W1deriv Q (Q*z) hQ hz (mul_ne_zero hQ0 hz0)).comp z hc)).add
    ((W1deriv Q (Q/z) hQ hz' (div_ne_zero hQ0 hz0)).comp z hd)
  have he : K Q =ᶠ[𝓝 z] (fun w => w/(1-w)^2+W 1 Q (Q*w)+W 1 Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id hz0, evNe181 continuousAt_id hz1,
      evNorm181 hc.continuousAt hz, evNorm181 hd.continuousAt hz'] with w hw hw1 hw2 hw3
    exact Khead Q w hQ hQ0 hw hw1 hw2 hw3
  convert h.congr_of_eventuallyEq he using 1 <;> (try rfl) <;>
    field_simp [hz0,hQ0,sub_ne_zero.mpr hz1.symm] <;> ring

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
    first | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id a).const_mul a⁻¹ | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹) | simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹
  have hd2 : HasDerivAt (fun t : ℂ => t*z) z a := by
    first | (have hsimpa_aux := (hasDerivAt_id a).mul_const z; simp only [one_mul] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).mul_const z; simp only [one_mul] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id a).mul_const z | (delta one_mul; simpa only [one_mul] using (hasDerivAt_id a).mul_const z) | simpa only [one_mul] using (hasDerivAt_id a).mul_const z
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

private noncomputable abbrev qp := qPochhammerInfinity
private noncomputable abbrev B := thetaPair212
private noncomputable def E (q : ℂ) : ℂ := qp q q
private noncomputable def U (q : ℂ) : ℂ := qp (-q) q

private theorem diskPow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private theorem poch_ne (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    qp z Q ≠ 0 :=
  qPochhammerInfinity_ne_zero z Q hQ
    (qPochhammerFactor_ne_zero_of_norm_lt_one hz hQ)

private theorem E_ne (Q : ℂ) (hQ : ‖Q‖ < 1) : E Q ≠ 0 :=
  poch_ne Q Q hQ hQ

private theorem U_ne (Q : ℂ) (hQ : ‖Q‖ < 1) : U Q ≠ 0 :=
  poch_ne Q (-Q) hQ (by simpa using hQ)

private theorem unit_avoid (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : ‖z‖=1) (hz1 : z ≠ 1) : ∀ m : ℤ, z ≠ Q^m := by
  intro m hm
  have he : ‖Q‖^m=‖Q‖^(0:ℤ) := by rw [zpow_zero,← norm_zpow,← hm,hz]
  have hm0 : m=0 := zpow_right_injective₀ (norm_pos_iff.mpr hQ0) (ne_of_lt hQ) he
  exact hz1 (by simpa [hm0] using hm)

private theorem BnegOne (Q : ℂ) (hQ : ‖Q‖ < 1) :
    B Q (-1)=2*U Q^2 := by
  change qPochhammerInf (-1) Q*qPochhammerInf (Q/(-1)) Q=_
  rw [poch_head212 Q (-1) hQ]
  simp only [mul_neg,mul_one,div_neg,div_one,sub_neg_eq_add]
  change (1+1)*U Q*U Q=2*U Q^2
  ring

private theorem phi_neg (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    phi (-Q)=E Q/U Q := by
  have hphi : phi (-Q)=ramanujanTheta (-Q) (-Q) := by
    unfold phi ramanujanTheta
    apply tsum_congr
    intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (-Q) (-Q) (-Q)
      (neg_ne_zero.mpr hQ0) (neg_ne_zero.mpr hQ0) (by ring) n,
      div_self (neg_ne_zero.mpr hQ0),one_zpow,one_mul]
  have h2 := diskPow Q hQ 2 (by decide)
  have hd : ‖(-Q)*(-Q)‖ < 1 := by
    rw [show (-Q)*(-Q)=Q^2 by ring]; exact h2
  rw [hphi,ramanujanTheta_eq_thetaProduct _ _ (neg_ne_zero.mpr hQ0)
    (neg_ne_zero.mpr hQ0) hd]
  let A := qp Q (Q^2)
  have hs : E Q=A*E (Q^2) := by
    simpa only [E,A,← pow_two] using qPochhammerInfinity_even_odd Q Q hQ
  have hm : E Q*U Q=E (Q^2) := qPochhammerInfinity_mul_neg Q Q hQ
  have hau : A*U Q=1 := by
    apply mul_right_cancel₀ (E_ne _ h2)
    calc
      _ = E Q*U Q := by rw [hs]; ring
      _ = _ := by rw [hm,one_mul]
  unfold ramanujanThetaProduct
  rw [neg_neg,show (-Q)*(-Q)=Q^2 by ring]
  change A*A*E (Q^2)=E Q/U Q
  apply (eq_div_iff (U_ne Q hQ)).2
  calc
    _ = (A*U Q)*(A*E (Q^2)) := by ring
    _ = _ := by rw [hau,one_mul,← hs]

private lemma cubeMajor (Q : ℂ) (hQ : ‖Q‖ < 1) (r : ℝ)
    (hr0 : 0 < r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^3*r^n/(1-‖Q‖)) := by
  have hg : Summable (fun n : ℕ => (n : ℝ)^3*r^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 3
      (by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr)
  have hs := hg.comp_injective (show Function.Injective (fun n : ℕ => n+1) from
    fun _ _ h => Nat.add_right_cancel h)
  apply (hs.mul_right (r⁻¹*(1-‖Q‖)⁻¹)).congr
  intro n
  change ((n+1 : ℕ) : ℝ)^3*r^(n+1)*(r⁻¹*(1-‖Q‖)⁻¹) = _
  rw [pow_succ]
  field_simp [ne_of_gt hr0, ne_of_gt (sub_pos.mpr hQ)] <;> ring

private lemma cubeBound (Q z : ℂ) (hQ : ‖Q‖ < 1) {r : ℝ}
    (hzr : ‖z‖ ≤ r) (n : ℕ) :
    ‖((n+1 : ℕ) : ℂ)^3*z^n/(1-Q^(n+1))‖ ≤
      ((n+1 : ℕ) : ℝ)^3*r^n/(1-‖Q‖) := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)^3*‖z‖^n/(1-‖Q‖) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) (denLower181 Q hQ n)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr _) (by positivity))
      (sub_nonneg.mpr hQ.le)

/-! ## The cubic weighted derivative -/

private lemma W2deriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    HasDerivAt (W 2 Q) (W 3 Q z/z) z := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hm : z ∈ Metric.ball (0:ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using hzr
  have hzero : (0:ℂ) ∈ Metric.ball (0:ℂ) r := Metric.mem_ball_self hr0
  have hd : HasDerivAt
      (fun w : ℂ => ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^2*w^(n+1)/(1-Q^(n+1)))
      (∑' n : ℕ, ((n+1 : ℕ) : ℂ)^3*z^n/(1-Q^(n+1))) z := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (w : ℂ) => ((n+1 : ℕ) : ℂ)^2*w^(n+1)/(1-Q^(n+1)))
      (g' := fun (n : ℕ) (w : ℂ) => ((n+1 : ℕ) : ℂ)^3*w^n/(1-Q^(n+1)))
      (u := fun n : ℕ => ((n+1 : ℕ) : ℝ)^3*r^n/(1-‖Q‖))
      (t := Metric.ball (0:ℂ) r) (y₀ := (0:ℂ)) (y := z)
      (cubeMajor Q hQ r hr0 hr) Metric.isOpen_ball
      (convex_ball (0:ℂ) r).isPreconnected ?_ ?_ hzero ?_ hm
    · intro n w _
      have h := ((hasDerivAt_pow (n+1) w).const_mul (((n+1 : ℕ) : ℂ)^2)).div_const
        (1-Q^(n+1))
      convert h using 1 <;> (try rfl) <;> simp [pow_succ, mul_assoc] <;> ring
    · intro n w hw
      have hw' : ‖w‖ < r := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      exact cubeBound Q w hQ hw'.le n
    · simp [pow_succ]
  have he : W 3 Q z/z = ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^3*z^n/(1-Q^(n+1)) := by
    apply (div_eq_iff hz0).2
    rw [← tsum_mul_right]
    unfold W
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  rw [he]
  change HasDerivAt
    (fun w : ℂ => ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^2*w^(n+1)/(1-Q^(n+1)))
    (∑' n : ℕ, ((n+1 : ℕ) : ℂ)^3*z^n/(1-Q^(n+1))) z
  exact hd

private lemma headNearNeg (Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∀ᶠ w in 𝓝 (-1:ℂ), w ≠ 0 ∧ w ≠ 1 ∧ ‖Q*w‖ < 1 ∧ ‖Q/w‖ < 1 := by
  have hc : HasDerivAt (fun w : ℂ => Q*w) Q (-1) := by
    first | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id (-1:ℂ)).const_mul Q | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id (-1:ℂ)).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id (-1:ℂ)).const_mul Q
  have hd := inverseDerivative Q (-1) (by norm_num)
  filter_upwards [evNe181 continuousAt_id (by norm_num : (-1:ℂ) ≠ 0),
    evNe181 continuousAt_id (by norm_num : (-1:ℂ) ≠ 1),
    evNorm181 hc.continuousAt (by simpa using hQ),
    evNorm181 hd.continuousAt (by simpa using hQ)] with w hw0 hw1 hw2 hw3
  exact ⟨hw0,hw1,hw2,hw3⟩

private lemma KsecondSeries (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    HasDerivAt (deriv (K Q)) (1/8+2*W 3 Q (-Q)) (-1) := by
  have hc : HasDerivAt (fun w : ℂ => Q*w) Q (-1) := by
    first | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id (-1:ℂ)).const_mul Q | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id (-1:ℂ)).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id (-1:ℂ)).const_mul Q
  have hd : HasDerivAt (fun w : ℂ => Q/w) (-Q) (-1) := by
    convert inverseDerivative Q (-1) (by norm_num) using 1 <;> norm_num
  have hW := W2deriv Q (-Q) hQ (by simpa using hQ) (neg_ne_zero.mpr hQ0)
  have hWc : HasDerivAt (W 2 Q) (W 3 Q (-Q)/(-Q)) (Q*(-1)) := by
    simpa only [mul_neg,mul_one] using hW
  have hWd : HasDerivAt (W 2 Q) (W 3 Q (-Q)/(-Q)) (Q/(-1)) := by
    simpa only [div_neg,div_one] using hW
  have hn := (hWc.comp (-1) hc).sub (hWd.comp (-1) hd)
  have hnum : HasDerivAt (fun w : ℂ => W 2 Q (Q*w)-W 2 Q (Q/w))
      (-2*W 3 Q (-Q)) (-1) := by
    change HasDerivAt (fun w : ℂ => W 2 Q (Q*w)-W 2 Q (Q/w))
      ((W 3 Q (-Q)/(-Q))*Q-(W 3 Q (-Q)/(-Q))*(-Q)) (-1) at hn
    convert hn using 1 <;> field_simp [hQ0] <;> ring
  have hquot : HasDerivAt (fun w : ℂ => (W 2 Q (Q*w)-W 2 Q (Q/w))/w)
      (2*W 3 Q (-Q)) (-1) := by
    have h := hnum.div (hasDerivAt_id (-1:ℂ)) (by norm_num)
    change HasDerivAt (fun w : ℂ => (W 2 Q (Q*w)-W 2 Q (Q/w))/w)
      (((-2*W 3 Q (-Q))*(-1)-(W 2 Q (Q*(-1))-W 2 Q (Q/(-1)))*1)/
        (-1:ℂ)^2) (-1) at h
    rw [show Q*(-1)= -Q by ring,show Q/(-1:ℂ)= -Q by ring,sub_self,zero_mul,sub_zero] at h
    convert h using 1 <;> norm_num <;> ring
  have hp : HasDerivAt (fun w : ℂ => 1+w) 1 (-1) := by
    first | (have hsimpa_aux := (hasDerivAt_const (-1:ℂ) (1:ℂ)).add (hasDerivAt_id (-1:ℂ)); simp at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (hasDerivAt_const (-1:ℂ) (1:ℂ)).add (hasDerivAt_id (-1:ℂ)); simp at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact (hasDerivAt_const (-1:ℂ) (1:ℂ)).add (hasDerivAt_id (-1:ℂ))
          | (convert (hasDerivAt_const (-1:ℂ) (1:ℂ)).add (hasDerivAt_id (-1:ℂ)) using 2 <;> first | rfl | (funext n; simp) | simp)
          | simpa using (hasDerivAt_const (-1:ℂ) (1:ℂ)).add (hasDerivAt_id (-1:ℂ))
  have hm : HasDerivAt (fun w : ℂ => 1-w) (-1) (-1) := by
    first | (have hsimpa_aux := (hasDerivAt_const (-1:ℂ) (1:ℂ)).sub (hasDerivAt_id (-1:ℂ)); simp at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := (hasDerivAt_const (-1:ℂ) (1:ℂ)).sub (hasDerivAt_id (-1:ℂ)); simp at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact (hasDerivAt_const (-1:ℂ) (1:ℂ)).sub (hasDerivAt_id (-1:ℂ))
          | (convert (hasDerivAt_const (-1:ℂ) (1:ℂ)).sub (hasDerivAt_id (-1:ℂ)) using 2 <;> first | rfl | (funext n; simp) | simp)
          | simpa using (hasDerivAt_const (-1:ℂ) (1:ℂ)).sub (hasDerivAt_id (-1:ℂ))
  have hhead : HasDerivAt (fun w : ℂ => (1+w)/(1-w)^3) (1/8) (-1) := by
    have h := hp.div (hm.pow 3) (by norm_num)
    change HasDerivAt (fun w : ℂ => (1+w)/(1-w)^3)
      ((1*(1-(-1:ℂ))^3-(1+(-1:ℂ))*((3:ℂ)*(1-(-1:ℂ))^2*(-1)))/
        ((1-(-1:ℂ))^3)^2) (-1) at h
    convert h using 1 <;> norm_num
  have he : deriv (K Q) =ᶠ[𝓝 (-1:ℂ)]
      (fun w => (1+w)/(1-w)^3+(W 2 Q (Q*w)-W 2 Q (Q/w))/w) := by
    filter_upwards [headNearNeg Q hQ] with w hw
    exact (KheadDeriv Q w hQ hQ0 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).deriv
  exact (hhead.add hquot).congr_of_eventuallyEq he

/-! ## The second derivative from the squared theta quotient

The differentiated addition formula gives the local identity
K(z) = K(-1) + C F(z)^2, where
C = E^4/B(-1)^2 and F(z)=B(-z)/B(z).
F has a simple zero at -1.  We use the complex-analytic derivative
theorem to differentiate the product of F and deriv F; no differentiation
at a pole and no removable-singularity assumption are needed.
-/

private lemma BnegOne_ne (Q : ℂ) (hQ : ‖Q‖ < 1) : B Q (-1) ≠ 0 := by
  rw [BnegOne Q hQ]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (U_ne Q hQ))

private lemma Bneg_near (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hz : z ≠ -1) (h1 : ‖Q*z‖ < 1) (h2 : ‖Q/z‖ < 1) :
    B Q (-z) ≠ 0 := by
  change thetaPair212 Q (-z) ≠ 0
  rw [thetaPair_head212 Q (-z) hQ]
  change (1-(-z))*(qPochhammerInf (Q*(-z)) Q*qPochhammerInf (Q/(-z)) Q) ≠ 0
  have hf : 1-(-z) ≠ 0 := by
    intro h
    apply hz
    linear_combination h
  exact mul_ne_zero hf (mul_ne_zero
    (poch_ne181 Q (Q*(-z)) hQ (by simpa only [mul_neg,norm_neg] using h1))
    (poch_ne181 Q (Q/(-z)) hQ (by simpa only [div_neg,norm_neg] using h2)))

private lemma KsecondProduct (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    HasDerivAt (deriv (K Q)) (2*E Q^8/(B Q (-1))^4) (-1) := by
  let F : ℂ → ℂ := fun w => B Q (-w)/B Q w
  let C : ℂ := E Q^4/(B Q (-1))^2
  have hb : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (B Q) w :=
    fun w hw => thetaPair_differentiableAt212 Q w hQ hw
  have hBn : B Q (-1) ≠ 0 := BnegOne_ne Q hQ
  have hBnear : ∀ᶠ w in 𝓝 (-1:ℂ), B Q w ≠ 0 :=
    evNe181 (hb (-1) (by norm_num)).continuousAt hBn
  have hla : DifferentiableAt ℂ (thetaLog212 Q) (-1) :=
    (thetaLogDeriv_neg181 Q hQ0 hQ).differentiableAt
  have he : K Q =ᶠ[𝓝 (-1:ℂ)] (fun w => K Q (-1)+C*(F w)^2) := by
    filter_upwards [headNearNeg Q hQ,hBnear] with w hw hBw
    by_cases hwa : w = -1
    · subst w
      simp [F,show B Q 1 = 0 from thetaPair_one212 Q hQ]
    · have hneg := Bneg_near Q w hQ hwa hw.2.2.1 hw.2.2.2
      have hLw := (Lhead Q w hQ hQ0 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2).differentiableAt
      have hh := Kdiff Q (-1) w hQ hQ0 (by norm_num) hw.1 hBn hBw
        (by simpa only [neg_one_mul] using hneg) hla hLw
      change K Q (-1)-K Q w =
        -E Q^4*B Q ((-1:ℂ)⁻¹*w)*B Q ((-1:ℂ)*w)/
          (B Q ((-1:ℂ)⁻¹)*B Q (-1)*(B Q w)^2) at hh
      simp only [inv_neg,inv_one,neg_one_mul] at hh
      change K Q w=K Q (-1)+C*(F w)^2
      calc
        _ = K Q (-1)+E Q^4*B Q (-w)*B Q (-w)/
            (B Q (-1)*B Q (-1)*(B Q w)^2) := by linear_combination -hh
        _ = _ := by
          dsimp only [C,F]
          field_simp [hBn,hBw] <;> ring
  have hFnear : ∀ᶠ w in 𝓝 (-1:ℂ), DifferentiableAt ℂ F w := by
    filter_upwards [headNearNeg Q hQ,hBnear] with w hw hBw
    have hn : HasDerivAt (fun z : ℂ => -z) (-1) w := by
      first | (have hsimpa_aux := (hasDerivAt_id w).neg; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id w).neg; simp at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id w).neg | (convert (hasDerivAt_id w).neg using 2 <;> first | rfl | (funext n; simp) | simp) | simpa using (hasDerivAt_id w).neg
    exact ((hb (-w) (neg_ne_zero.mpr hw.1)).comp w hn.differentiableAt).div
      (hb w hw.1) hBw
  have hFzero : F (-1)=0 := by
    dsimp only [F]
    rw [neg_neg,show B Q 1=0 from thetaPair_one212 Q hQ,zero_div]
  have hF : HasDerivAt F (E Q^2/B Q (-1)) (-1) := by
    have hb1 : HasDerivAt (B Q) (-E Q^2) 1 := by
      have h := (hb 1 one_ne_zero).hasDerivAt
      change HasDerivAt (B Q) (deriv (thetaPair212 Q) 1) 1 at h
      rw [thetaPair_deriv_one212 Q hQ] at h
      exact h
    have hb1' : HasDerivAt (B Q) (-E Q^2) (-(-1:ℂ)) := by
      simpa only [neg_neg] using hb1
    have hn : HasDerivAt (fun w : ℂ => -w) (-1) (-1) := by
      first | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).neg; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (-1:ℂ)).neg; simp at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id (-1:ℂ)).neg | (convert (hasDerivAt_id (-1:ℂ)).neg using 2 <;> first | rfl | (funext n; simp) | simp) | simpa using (hasDerivAt_id (-1:ℂ)).neg
    have hc : HasDerivAt (fun w : ℂ => B Q (-w)) (E Q^2) (-1) := by
      convert hb1'.comp (-1) hn using 1 <;> (try rfl) <;> ring
    have h := hc.div (hb (-1) (by norm_num)).hasDerivAt hBn
    change HasDerivAt F
      ((E Q^2*B Q (-1)-B Q (-(-1:ℂ))*deriv (B Q) (-1))/(B Q (-1))^2) (-1) at h
    rw [neg_neg,show B Q 1=0 from thetaPair_one212 Q hQ,zero_mul,sub_zero] at h
    convert h using 1 <;> field_simp [hBn] <;> ring
  have hDF : DifferentiableAt ℂ (deriv F) (-1) := by
    rcases eventually_nhds_iff.mp hFnear with ⟨s,hs,ho,hm⟩
    have hOn : DifferentiableOn ℂ F s := by
      intro w hw
      exact (hs w hw).differentiableWithinAt
    exact (hOn.deriv ho (-1) hm).differentiableAt (ho.mem_nhds hm)
  have hdEq : deriv (K Q) =ᶠ[𝓝 (-1:ℂ)] (fun w => 2*C*(F w*deriv F w)) := by
    filter_upwards [he.deriv,hFnear] with w hw hfw
    have h := (hasDerivAt_const w (K Q (-1))).add ((hfw.hasDerivAt.pow 2).const_mul C)
    change HasDerivAt (fun z => K Q (-1)+C*(F z)^2)
      (0+C*((2:ℂ)*(F w)^1*deriv F w)) w at h
    change deriv (K Q) w=2*C*(F w*deriv F w)
    rw [hw,h.deriv]
    ring
  have h := (hF.mul hDF.hasDerivAt).const_mul (2*C)
  change HasDerivAt (fun w => 2*C*(F w*deriv F w))
    (2*C*((E Q^2/B Q (-1))*deriv F (-1)+F (-1)*deriv (deriv F) (-1))) (-1) at h
  rw [hFzero,zero_mul,add_zero,hF.deriv] at h
  have hcoef : 2*C*((E Q^2/B Q (-1))*(E Q^2/B Q (-1))) =
      2*E Q^8/(B Q (-1))^4 := by
    dsimp only [C]
    field_simp [hBn] <;> ring
  rw [hcoef] at h
  exact h.congr_of_eventuallyEq hdEq

private lemma eightSquares (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    phi (-Q)^8=1+16*W 3 Q (-Q) := by
  have h := (KsecondSeries Q hQ hQ0).deriv.symm.trans
    (KsecondProduct Q hQ hQ0).deriv
  rw [BnegOne Q hQ] at h
  have hval : 2*E Q^8/(2*U Q^2)^4=phi (-Q)^8/8 := by
    rw [phi_neg Q hQ hQ0]
    field_simp [U_ne Q hQ] <;> ring
  rw [hval] at h
  linear_combination -8*h

/-- Entry 18.2.3: `entry03` holds for all parameters. -/
theorem entry_18_2_3 (q : ℂ) : RNotes.PartI.Chapter18.entry03 q := by
  unfold entry03
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    have hphi : phi 0=1 := by
      unfold phi
      rw [tsum_eq_single (0:ℤ)]
      · norm_num
      · intro n hn
        simp [zero_zpow,pow_ne_zero 2 hn]
    simp [hphi,pow_succ]
  · have h := eightSquares (-q) (by simpa using hq) (neg_ne_zero.mpr hq0)
    rw [neg_neg] at h
    have hW : W 3 (-q) q = ∑' n : ℕ, (n+1 : ℕ)^3*q^(n+1)/(1-(-q)^(n+1)) := by
      unfold W
      apply tsum_congr
      intro n
      push_cast <;> ring
    rw [hW] at h
    exact h

end RNotes.PartI.Chapter18.Entry_18_2_3


