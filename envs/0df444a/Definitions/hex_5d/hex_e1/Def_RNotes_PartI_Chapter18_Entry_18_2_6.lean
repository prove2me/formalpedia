-- Prove2me | Definitions.hex_5d.hex_e1.Def_RNotes_PartI_Chapter18_Entry_18_2_6
-- name    : RNotes_PartI_Chapter18_Entry_18_2_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T11:18:55.232385+00:00
-- url     : https://prove2.me/theorems/5de12e22-c7fe-5283-bd10-ecd1e08ad435
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_6
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 53 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_6 of the rnote repository at 968ff9e5.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 18.2.6

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.6.
The statement is the proposition `RNotes.PartI.Chapter18.entry06` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_6

open RNotes RNotes.PartI.Chapter18

/- The private theta-log derivative machinery below is adapted verbatim
   from Entry_18_2_2 at the pinned revision, omitting unused sections. -/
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

private lemma W2summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℂ)^2*z^(n+1)/(1-Q^(n+1))) := by
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have h := (squareMajor Q hQ r hr0 hr).of_norm_bounded (squareBound Q z hQ hzr.le)
  apply (h.mul_left z).congr
  intro n
  rw [pow_succ]
  ring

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


private lemma KdiskDeriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    HasDerivAt (K Q) ((W 2 Q z-W 2 Q (Q/z))/z) z := by
  have hd := inverseDerivative Q z hz0
  have h := (W1deriv Q z hQ hz hz0).add
    ((W1deriv Q (Q/z) hQ hz' (div_ne_zero hQ0 hz0)).comp z hd)
  have he : K Q =ᶠ[𝓝 z] (fun w => W 1 Q w+W 1 Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id hz0, evNorm181 continuousAt_id hz,
      evNorm181 hd.continuousAt hz'] with w hw hw1 hw2
    exact Kdisk Q w hQ hQ0 hw hw1 hw2
  convert h.congr_of_eventuallyEq he using 1 <;> (try rfl) <;> field_simp [hz0,hQ0] <;> ring


private lemma LdiskNear (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (thetaLog212 Q) w := by
  filter_upwards [evNe181 continuousAt_id hz0, evNorm181 continuousAt_id hz,
    evNorm181 (inverseDerivative Q z hz0).continuousAt hz'] with w hw hw1 hw2
  exact (Ldisk Q w hQ hQ0 hw hw1 hw2).differentiableAt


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

/-- The second logarithmic derivative of the theta log derivative, obtained
by differentiating Kdiff at z=a.  Its numerator vanishes simply there. -/
private lemma Ksecond (Q a d : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (ha0 : a ≠ 0) (ha : thetaPair212 Q a ≠ 0)
    (ha2 : thetaPair212 Q (a*a) ≠ 0)
    (hla : DifferentiableAt ℂ (thetaLog212 Q) a)
    (hlnear : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (thetaLog212 Q) z)
    (hd : HasDerivAt (K Q) d a) :
    a*d = (qPochhammerInf Q Q)^6*a*thetaPair212 Q (a*a)/(thetaPair212 Q a)^4 := by
  let B := thetaPair212 Q
  let E := qPochhammerInf Q Q
  have hai : a⁻¹ ≠ 0 := inv_ne_zero ha0
  have hia : a⁻¹*a = 1 := inv_mul_cancel₀ ha0
  have hbi : B a⁻¹ ≠ 0 := by
    rw [show B a⁻¹ = -B a/a from pairInv Q a hQ hQ0 ha0]
    exact div_ne_zero (neg_ne_zero.mpr ha) ha0
  have hb (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℂ B w :=
    thetaPair_differentiableAt212 Q w hQ hw
  have hd1 : HasDerivAt (fun z : ℂ => a⁻¹*z) a⁻¹ a := by
    first | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id a).const_mul a⁻¹ | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹) | simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹
  have hd2 : HasDerivAt (fun z : ℂ => a*z) a a := by
    first | (have hsimpa_aux := (hasDerivAt_id a).const_mul a; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul a; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id a).const_mul a | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul a) | simpa only [mul_one] using (hasDerivAt_id a).const_mul a
  have hb1 : HasDerivAt B (-E^2) 1 := by
    have h := (hb 1 one_ne_zero).hasDerivAt
    change HasDerivAt B (deriv (thetaPair212 Q) 1) 1 at h
    rw [thetaPair_deriv_one212 Q hQ] at h
    exact h
  have hb1' : HasDerivAt B (-E^2) (a⁻¹*a) := by rw [hia]; exact hb1
  have hdB := hb1'.comp a hd1
  have hg2 := (hb (a*a) (mul_ne_zero ha0 ha0)).comp a hd2.differentiableAt
  let g := fun z : ℂ => E^4*B (a*z)/(B a⁻¹*B a*(B z)^2)
  have hg : DifferentiableAt ℂ g a := by
    dsimp only [g]
    exact ((differentiableAt_const (E^4)).mul hg2).div
      ((differentiableAt_const (B a⁻¹*B a)).mul ((hb a ha0).pow 2))
      (mul_ne_zero (mul_ne_zero hbi ha) (pow_ne_zero _ ha))
  have hR : HasDerivAt (fun z : ℂ => K Q a+B (a⁻¹*z)*g z)
      ((-E^2*a⁻¹)*g a) a := by
    have h := (hasDerivAt_const a (K Q a)).add (hdB.mul hg.hasDerivAt)
    change HasDerivAt (fun z : ℂ => K Q a+B (a⁻¹*z)*g z)
      (0+((-E^2*a⁻¹)*g a+B (a⁻¹*a)*deriv g a)) a at h
    rw [hia,show B 1 = 0 from thetaPair_one212 Q hQ,zero_mul,add_zero,zero_add] at h
    exact h
  have he : (fun z : ℂ => K Q a+B (a⁻¹*z)*g z) =ᶠ[𝓝 a] K Q := by
    filter_upwards [evNe181 continuousAt_id ha0,
      evNe181 (hb a ha0).continuousAt ha, evNe181 hg2.continuousAt ha2,
      hlnear] with z hz0 hz haz hlz
    have hh := Kdiff Q a z hQ hQ0 ha0 hz0 ha hz haz hla hlz
    change K Q a-K Q z =
      -E^4*B (a⁻¹*z)*B (a*z)/(B a⁻¹*B a*(B z)^2) at hh
    dsimp only [g]
    calc
      _ = K Q a + E^4*B (a⁻¹*z)*B (a*z)/(B a⁻¹*B a*(B z)^2) := by ring
      _ = _ := by linear_combination hh
  have hh := (hd.congr_of_eventuallyEq he).deriv.symm.trans hR.deriv
  change a*d = E^6*a*B (a*a)/(B a)^4
  rw [hh]
  dsimp only [g]
  rw [show B a⁻¹ = -B a/a from pairInv Q a hQ hQ0 ha0]
  field_simp [ha0,ha] <;> ring

private lemma P_ne (Q a : ℂ) (hQ : ‖Q‖ < 1) (ha : ‖a‖ < 1) :
    qPochhammerInf a Q ≠ 0 := poch_ne181 Q a hQ ha

private lemma pair_at_neg_one (Q : ℂ) (hQ : ‖Q‖ < 1) :
    thetaPair212 Q (-1) = 2*qPochhammerInf (-Q) Q^2 := by
  unfold thetaPair212
  rw [poch_head212 Q (-1) hQ]
  simp only [mul_neg,mul_one,div_neg,div_one,sub_neg_eq_add]
  ring

private lemma pair_half (Q a : ℂ) (ha0 : a ≠ 0) (h : Q = a^2) :
    thetaPair212 Q a = qPochhammerInf a Q^2 := by
  have he : Q/a = a := by rw [h]; field_simp [ha0]
  rw [thetaPair212,he]
  ring

private lemma W2difference (Q z w : ℂ) (hQ : ‖Q‖ < 1)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    W 2 Q z-W 2 Q w =
      ∑' n : ℕ, (((n+1 : ℕ) : ℂ)^2*(z^(n+1)-w^(n+1))/(1-Q^(n+1))) := by
  unfold W
  rw [← (W2summable Q z hQ hz).tsum_sub (W2summable Q w hQ hw)]
  apply tsum_congr
  intro n
  ring


/-! ## Odd weighted Lambert series at the two square roots -/

private noncomputable def oddLam (Q z : ℂ) : ℂ :=
  ∑' n : ℕ, (((2*n+1 : ℕ) : ℂ)^2*z^(2*n+1)/(1-Q^(2*n+1)))

private lemma oddDifference (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    W 2 Q z-W 2 Q (-z) = 2*oddLam Q z := by
  have hn : ‖-z‖ < 1 := by simpa only [norm_neg] using hz
  rw [W2difference Q z (-z) hQ hz hn]
  let f := fun n : ℕ => ((n+1 : ℕ) : ℂ)^2*
    (z^(n+1)-(-z)^(n+1))/(1-Q^(n+1))
  have hf : Summable f := by
    apply ((W2summable Q z hQ hz).sub (W2summable Q (-z) hQ hn)).congr
    intro n
    dsimp only [f]
    ring
  have hodd (n : ℕ) : f (2*n) =
      2*(((2*n+1 : ℕ) : ℂ)^2*z^(2*n+1)/(1-Q^(2*n+1))) := by
    have hsign : (-z)^(2*n+1) = -(z^(2*n+1)) := by
      rw [pow_succ,pow_mul,neg_sq,← pow_mul,pow_succ]
      ring
    dsimp only [f]
    rw [hsign]
    ring
  have heven (n : ℕ) : f (2*n+1) = 0 := by
    dsimp only [f]
    rw [show 2*n+1+1=2*(n+1) by omega, pow_mul z, pow_mul (-z),neg_sq,sub_self]
    simp
  change (∑' n : ℕ, f n) = _
  rw [← tsum_even_add_odd
    (hf.comp_injective (show Function.Injective (fun n : ℕ => 2*n) from by
      intro i j hij
      change 2*i = 2*j at hij
      omega))
    (hf.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) from by
      intro i j hij
      change 2*i+1 = 2*j+1 at hij
      omega))]
  simp only [hodd,heven,tsum_zero,add_zero,tsum_mul_left,oddLam]

private lemma negShift (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    thetaPair212 Q (-Q) = thetaPair212 Q (-1) := by
  have h := thetaPair_shift212 Q (-1) hQ hQ0 (by norm_num)
  simpa only [mul_neg,mul_one,div_neg,div_one,neg_neg] using h

private lemma oddLam_product (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    let Q := -(z^2)
    oddLam Q z =
      z*qPochhammerInf Q Q^6*qPochhammerInf (-Q) Q^2/
        qPochhammerInf (z^2) (Q^2)^4 := by
  dsimp only
  let Q := -(z^2)
  have hQ : ‖Q‖ < 1 := by
    dsimp only [Q]
    simpa only [norm_neg] using normPow_lt181 hz 1
  have hQ0 : Q ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hz0)
  have hQ2 : ‖Q^2‖ < 1 := normPow_lt181 hQ 1
  have hz2 : ‖z^2‖ < 1 := normPow_lt181 hz 1
  have hdiv : Q/z = -z := by
    dsimp only [Q]
    field_simp [hz0] <;> ring
  have hz' : ‖Q/z‖ < 1 := by rw [hdiv,norm_neg]; exact hz
  have hBz : thetaPair212 Q z = qPochhammerInf (z^2) (Q^2) := by
    unfold thetaPair212
    rw [hdiv]
    exact qPochhammerInfinity_mul_neg z Q hQ
  have hBzz : thetaPair212 Q (z*z) = 2*qPochhammerInf (-Q) Q^2 := by
    rw [show z*z = -Q by dsimp only [Q]; ring,negShift Q hQ hQ0,
      pair_at_neg_one Q hQ]
  have hb := P_ne (Q^2) (z^2) hQ2 hz2
  have hu := P_ne Q (-Q) hQ (by simpa only [norm_neg] using hQ)
  have hL := Ldisk Q z hQ hQ0 hz0 hz hz'
  have hN := LdiskNear Q z hQ hQ0 hz0 hz hz'
  have hD := KdiskDeriv Q z hQ hQ0 hz0 hz hz'
  have h := Ksecond Q z _ hQ hQ0 hz0
    (by rw [hBz]; exact hb)
    (by rw [hBzz]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hu))
    hL.differentiableAt hN hD
  rw [hdiv,hBz,hBzz,oddDifference Q z hQ hz] at h
  have he : 2*oddLam Q z =
      qPochhammerInf Q Q^6*z*(2*qPochhammerInf (-Q) Q^2)/
        qPochhammerInf (z^2) (Q^2)^4 := by
    calc
      _ = z*((2*oddLam Q z)/z) := by field_simp [hz0] <;> ring
      _ = _ := h
  change oddLam Q z = _
  calc
    _ = (1/2:ℂ)*(2*oddLam Q z) := by ring
    _ = _ := by rw [he]; ring

/-! ## A quartic product identity from the same theta addition formula -/

private lemma productQuartic (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    let Q := q^2
    qPochhammerInf (-q) Q^8-qPochhammerInf q Q^8 =
      16*q*qPochhammerInf (-Q) Q^8 := by
  dsimp only
  let Q := q^2
  let E := qPochhammerInf Q Q
  let a := qPochhammerInf q Q
  let b := qPochhammerInf (-q) Q
  let d := qPochhammerInf (-Q) Q
  let B := thetaPair212 Q
  have hQ : ‖Q‖ < 1 := normPow_lt181 hq 1
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have he0 : E ≠ 0 := P_ne Q Q hQ hQ
  have ha0 : a ≠ 0 := P_ne Q q hQ hq
  have hb0 : b ≠ 0 := P_ne Q (-q) hQ (by simpa only [norm_neg] using hq)
  have hd0 : d ≠ 0 := P_ne Q (-Q) hQ (by simpa only [norm_neg] using hQ)
  have hBa : B q=a^2 := pair_half Q q hq0 rfl
  have hBb : B (-q)=b^2 := pair_half Q (-q) (neg_ne_zero.mpr hq0)
    (by dsimp only [Q]; ring)
  have hBd : B (-1)=2*d^2 := pair_at_neg_one Q hQ
  have hBm : B (-1) ≠ 0 := by
    rw [hBd]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hd0)
  have hBp : B q ≠ 0 := by rw [hBa]; exact pow_ne_zero 2 ha0
  have hBn : B (-q) ≠ 0 := by rw [hBb]; exact pow_ne_zero 2 hb0
  have hLm := (thetaLogDeriv_neg181 Q hQ0 hQ).differentiableAt
  have hLp : DifferentiableAt ℂ (thetaLog212 Q) q :=
    (thetaLogDeriv_q181 q hq0 hq).differentiableAt
  have hLn : DifferentiableAt ℂ (thetaLog212 Q) (-q) := by
    simpa only [Q,neg_sq] using
      (thetaLogDeriv_q181 (-q) (neg_ne_zero.mpr hq0)
        (by simpa only [norm_neg] using hq)).differentiableAt
  have h1 := Kdiff Q (-1) q hQ hQ0 (by norm_num) hq0 hBm hBp
    (by simpa only [neg_one_mul] using hBn) hLm hLp
  have h2 := Kdiff Q (-1) (-q) hQ hQ0 (by norm_num) (neg_ne_zero.mpr hq0)
    hBm hBn (by simpa only [neg_one_mul,neg_neg] using hBp) hLm hLn
  have hm : B (q*(-q))=B (-1) := by
    rw [show q*(-q) = -Q by dsimp only [Q]; ring]
    exact negShift Q hQ hQ0
  have h3 := Kdiff Q q (-q) hQ hQ0 hq0 (neg_ne_zero.mpr hq0) hBp hBn
    (by change B (q*(-q)) ≠ 0; rw [hm]; exact hBm) hLp hLn
  change K Q (-1)-K Q q =
    -E^4*B ((-1:ℂ)⁻¹*q)*B ((-1:ℂ)*q)/
      (B ((-1:ℂ)⁻¹)*B (-1)*(B q)^2) at h1
  change K Q (-1)-K Q (-q) =
    -E^4*B ((-1:ℂ)⁻¹*(-q))*B ((-1:ℂ)*(-q))/
      (B ((-1:ℂ)⁻¹)*B (-1)*(B (-q))^2) at h2
  change K Q q-K Q (-q) =
    -E^4*B (q⁻¹*(-q))*B (q*(-q))/(B q⁻¹*B q*(B (-q))^2) at h3
  simp only [inv_neg,inv_one,neg_one_mul,neg_neg] at h1 h2
  rw [hBa,hBb,hBd] at h1 h2
  rw [show q⁻¹*(-q) = -1 by rw [mul_neg,inv_mul_cancel₀ hq0],hm,
    show B q⁻¹ = -B q/q from pairInv Q q hQ hQ0 hq0,hBa,hBb,hBd] at h3
  have h1' : (K Q (-1)-K Q q)*(4*d^4*a^4) = -E^4*b^4 := by
    have hn : (2*d^2)*(2*d^2)*(a^2)^2 ≠ 0 := by
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd0))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd0)))
        (pow_ne_zero 2 (pow_ne_zero 2 ha0))
    have ht := (div_eq_iff hn).mp h1.symm
    linear_combination -ht
  have h2' : (K Q (-1)-K Q (-q))*(4*d^4*b^4) = -E^4*a^4 := by
    have hn : (2*d^2)*(2*d^2)*(b^2)^2 ≠ 0 := by
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd0))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd0)))
        (pow_ne_zero 2 (pow_ne_zero 2 hb0))
    have ht := (div_eq_iff hn).mp h2.symm
    linear_combination -ht
  have h3' : K Q q-K Q (-q)=4*q*E^4*d^4/(a^4*b^4) := by
    rw [h3]
    field_simp [hq0,ha0,hb0] <;> ring
  have h3'' : (K Q q-K Q (-q))*(a^4*b^4) = 4*q*E^4*d^4 :=
    ((div_eq_iff (mul_ne_zero (pow_ne_zero 4 ha0)
      (pow_ne_zero 4 hb0))).mp h3'.symm).symm
  have hh : E^4*(b^8-a^8-16*q*d^8)=0 := by
    linear_combination b^4*h1'-a^4*h2'+4*d^4*h3''
  have hf := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 4 he0)
  change b^8-a^8=16*q*d^8
  linear_combination hf

private lemma gauss_product06 (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.PartI.Chapter18.psi q =
      qPochhammerInf (q^2) (q^2)*qPochhammerInf (-q) q := by
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi q = _
  exact RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq

private noncomputable def A06 (r : ℂ) : ℂ :=
  ∑' n : ℕ, (((2*n+1 : ℕ) : ℂ)^2*r^(2*n+1)/(1+(r^2)^(2*n+1)))

private noncomputable def B06 (r : ℂ) : ℂ :=
  ∑' n : ℕ, ((-1:ℂ)^n*((2*n+1 : ℕ) : ℂ)^2*r^(2*n+1)/(1-(r^2)^(2*n+1)))

private lemma A06_eq (r : ℂ) : A06 r = oddLam (-(r^2)) r := by
  unfold A06 oddLam
  apply tsum_congr
  intro n
  have h : (-(r^2))^(2*n+1) = -((r^2)^(2*n+1)) := by
    rw [pow_succ,pow_mul,neg_sq,← pow_mul,pow_succ]
    ring
  rw [h,sub_neg_eq_add]

private lemma B06_eq (r : ℂ) : oddLam (r^2) (Complex.I*r) = Complex.I*B06 r := by
  unfold oddLam B06
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have hI : Complex.I^(2*n+1)=(-1:ℂ)^n*Complex.I := by
    rw [pow_succ,pow_mul,Complex.I_sq]
  rw [mul_pow,hI]
  ring

private lemma main06 (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    A06 r-B06 r=16*r^3*RNotes.PartI.Chapter18.psi ((r^2)^2)^6 := by
  let q := r^2
  let Q := q^2
  let e := qPochhammerInf Q Q
  let a := qPochhammerInf q Q
  let b := qPochhammerInf (-q) Q
  let d := qPochhammerInf (-Q) Q
  let p := qPochhammerInf (-q) (-q)
  let m := qPochhammerInf q (-q)
  let f := qPochhammerInf q q
  let u := qPochhammerInf (-q) q
  have hq : ‖q‖ < 1 := normPow_lt181 hr 1
  have hq0 : q ≠ 0 := pow_ne_zero 2 hr0
  have hQ : ‖Q‖ < 1 := normPow_lt181 hq 1
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have he0 : e ≠ 0 := P_ne Q Q hQ hQ
  have ha0 : a ≠ 0 := P_ne Q q hQ hq
  have hb0 : b ≠ 0 := P_ne Q (-q) hQ hnq
  have hpe : p=b*e := by
    have h := qPochhammerInfinity_even_odd (-q) (-q) hnq
    rw [neg_sq,show (-q)*(-q)=q^2 by ring] at h
    exact h
  have hfe : f=a*e := by
    have h := qPochhammerInfinity_even_odd q q hq
    rw [← pow_two] at h
    exact h
  have hpm : p*m=e := by
    have h := qPochhammerInfinity_mul_neg (-q) (-q) hnq
    first | (have hsimpa_aux := h; simp only [neg_neg,neg_sq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp only [neg_neg,neg_sq] at hsimpa_aux ⊢; exact hsimpa_aux) | exact h | (delta neg_neg; simpa only [neg_neg,neg_sq] using h) | (delta neg_sq; simpa only [neg_neg,neg_sq] using h) | simpa only [neg_neg,neg_sq] using h
  have hfu : f*u=e := qPochhammerInfinity_mul_neg q q hq
  have hbmu : b*m=1 := by
    apply mul_right_cancel₀ he0
    calc
      _ = p*m := by rw [hpe]; ring
      _ = _ := by rw [hpm,one_mul]
  have hau : a*u=1 := by
    apply mul_right_cancel₀ he0
    calc
      _ = f*u := by rw [hfe]; ring
      _ = _ := by rw [hfu,one_mul]
  have hsplit : e=qPochhammerInf Q (Q^2)*qPochhammerInf (Q^2) (Q^2) := by
    have h := qPochhammerInfinity_even_odd Q Q hQ
    rw [← pow_two] at h
    exact h
  have hab : a*b=qPochhammerInf Q (Q^2) :=
    qPochhammerInfinity_mul_neg q Q hQ
  have hed : e*d=qPochhammerInf (Q^2) (Q^2) :=
    qPochhammerInfinity_mul_neg Q Q hQ
  have hunit : a*b*d=1 := by
    apply mul_right_cancel₀ he0
    calc
      _ = a*b*(e*d) := by ring
      _ = e := by rw [hed,hab,← hsplit]
      _ = _ := by ring
  have hpsi : RNotes.PartI.Chapter18.psi Q=e*d^2 := by
    rw [gauss_product06 Q hQ]
    change qPochhammerInf (Q^2) (Q^2)*d=e*d^2
    rw [← hed]
    ring
  have hA := oddLam_product r hr hr0
  dsimp only at hA
  rw [← A06_eq] at hA
  simp only [neg_neg, neg_sq] at hA
  change A06 r=r*p^6*m^2/a^4 at hA
  have hA' : A06 r*a^4=r*e^6*b^4 := by
    calc
      _ = r*p^6*m^2 := ((div_eq_iff (pow_ne_zero 4 ha0)).mp hA.symm).symm
      _ = r*e^6*b^4*(b*m)^2 := by rw [hpe]; ring
      _ = _ := by rw [hbmu]; ring
  have hir : ‖Complex.I*r‖ < 1 := by
    simpa only [norm_mul,Complex.norm_I,one_mul] using hr
  have hir0 := mul_ne_zero Complex.I_ne_zero hr0
  have hi2 : (Complex.I*r)^2=-q := by
    rw [mul_pow,Complex.I_sq]
    dsimp only [q]
    ring
  have hB := oddLam_product (Complex.I*r) hir hir0
  dsimp only at hB
  simp only [hi2, neg_neg] at hB
  change oddLam q (Complex.I*r)=Complex.I*r*f^6*u^2/b^4 at hB
  change oddLam q (Complex.I*r)=_ at hB
  rw [show q=r^2 from rfl,B06_eq] at hB
  have hB' : B06 r*b^4=r*e^6*a^4 := by
    have h := ((div_eq_iff (pow_ne_zero 4 hb0)).mp hB.symm).symm
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      _ = (Complex.I*B06 r)*b^4 := by ring
      _ = Complex.I*r*f^6*u^2 := h
      _ = Complex.I*(r*e^6*a^4*(a*u)^2) := by rw [hfe]; ring
      _ = _ := by rw [hau]; ring
  have hquart := productQuartic q hq hq0
  change b^8-a^8=16*q*d^8 at hquart
  change A06 r-B06 r=16*r^3*RNotes.PartI.Chapter18.psi Q^6
  rw [hpsi]
  apply mul_right_cancel₀ (pow_ne_zero 4 (mul_ne_zero ha0 hb0))
  calc
    _ = (A06 r*a^4)*b^4-(B06 r*b^4)*a^4 := by ring
    _ = r*e^6*(b^8-a^8) := by rw [hA',hB']; ring
    _ = 16*r^3*e^6*d^8 := by rw [hquart]; dsimp only [q]; ring
    _ = 16*r^3*e^6*d^8*(a*b*d)^4 := by rw [hunit]; ring
    _ = _ := by ring

/-- Entry 18.2.6: `entry06` holds for all parameters. -/
theorem entry_18_2_6 (q r : ℂ) : RNotes.PartI.Chapter18.entry06 q r := by
  unfold RNotes.PartI.Chapter18.entry06
  rintro ⟨hq,hrq⟩
  subst q
  change ‖r^2‖ < 1 at hq
  have hr : ‖r‖ < 1 := by
    rw [norm_pow] at hq
    simpa only [abs_of_nonneg (norm_nonneg r)] using
      (sq_lt_one_iff_abs_lt_one ‖r‖).mp hq
  by_cases hr0 : r=0
  · subst r
    simp [zero_pow (show (3:ℕ) ≠ 0 by decide),
      show ∀ n : ℕ, 2*n+1 ≠ 0 by omega]
  · have h := main06 r hr hr0
    have ha : A06 r = ∑' n : ℕ,
        ((2*n+1 : ℕ)^2*r^(2*n+1)/(1+(r^2)^(2*n+1))) := by
      unfold A06
      apply tsum_congr
      intro n
      push_cast
      ring
    have hb : B06 r = ∑' n : ℕ,
        ((-1:ℂ)^n*(2*n+1 : ℕ)^2*r^(2*n+1)/(1-(r^2)^(2*n+1))) := by
      unfold B06
      apply tsum_congr
      intro n
      push_cast
      ring
    rw [← ha,← hb]
    linear_combination -(1/16:ℂ)*h

end RNotes.PartI.Chapter18.Entry_18_2_6


