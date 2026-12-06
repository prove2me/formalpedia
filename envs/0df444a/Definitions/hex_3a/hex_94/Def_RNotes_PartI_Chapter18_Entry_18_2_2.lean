-- Prove2me | Definitions.hex_3a.hex_94.Def_RNotes_PartI_Chapter18_Entry_18_2_2
-- name    : RNotes_PartI_Chapter18_Entry_18_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:04:55.679798+00:00
-- url     : https://prove2.me/theorems/3a94cf26-cc96-59f5-b33e-5eefb92c97dd
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 58 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_2 of the rnote repository at 10f18208.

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
# Part I, Entry 18.2.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.2.
The statement is the proposition `RNotes.PartI.Chapter18.entry02` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_2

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
    first | exact (hasDerivAt_id z).const_mul Q | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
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

private lemma KheadDeriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖Q*z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    HasDerivAt (K Q)
      ((1+z)/(1-z)^3+(W 2 Q (Q*z)-W 2 Q (Q/z))/z) z := by
  have hd := inverseDerivative Q z hz0
  have hc : HasDerivAt (fun w : ℂ => Q*w) Q z := by
    first | exact (hasDerivAt_id z).const_mul Q | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
  have hh : HasDerivAt (fun w : ℂ => w/(1-w)^2) ((1+z)/(1-z)^3) z := by
    have h := (hasDerivAt_id z).div
      (((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)).pow 2)
      (pow_ne_zero _ (sub_ne_zero.mpr hz1.symm))
    change HasDerivAt (fun w : ℂ => w/(1-w)^2)
      ((1*(1-z)^2-z*((2:ℂ)*(1-z)^1*(0-1)))/((1-z)^2)^2) z at h
    convert h using 1 <;> field_simp [sub_ne_zero.mpr hz1.symm] <;> ring
  have h := (hh.add ((W1deriv Q (Q*z) hQ hz (mul_ne_zero hQ0 hz0)).comp z hc)).add
    ((W1deriv Q (Q/z) hQ hz' (div_ne_zero hQ0 hz0)).comp z hd)
  have he : K Q =ᶠ[𝓝 z] (fun w => w/(1-w)^2+W 1 Q (Q*w)+W 1 Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id hz0, evNe181 continuousAt_id hz1,
      evNorm181 hc.continuousAt hz, evNorm181 hd.continuousAt hz'] with w hw hw1 hw2 hw3
    exact Khead Q w hQ hQ0 hw hw1 hw2 hw3
  convert h.congr_of_eventuallyEq he using 1 <;> (try rfl) <;>
    field_simp [hz0,hQ0,sub_ne_zero.mpr hz1.symm] <;> ring

private lemma LdiskNear (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (thetaLog212 Q) w := by
  filter_upwards [evNe181 continuousAt_id hz0, evNorm181 continuousAt_id hz,
    evNorm181 (inverseDerivative Q z hz0).continuousAt hz'] with w hw hw1 hw2
  exact (Ldisk Q w hQ hQ0 hw hw1 hw2).differentiableAt

private lemma LheadNear (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz : ‖Q*z‖ < 1) (hz' : ‖Q/z‖ < 1) :
    ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (thetaLog212 Q) w := by
  have hc : ContinuousAt (fun w : ℂ => Q*w) z := by fun_prop
  filter_upwards [evNe181 continuousAt_id hz0, evNe181 continuousAt_id hz1,
    evNorm181 hc hz, evNorm181 (inverseDerivative Q z hz0).continuousAt hz'] with w hw hw1 hw2 hw3
  exact (Lhead Q w hQ hQ0 hw hw1 hw2 hw3).differentiableAt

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
    first | exact (hasDerivAt_id a).const_mul a⁻¹ | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹) | simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹
  have hd2 : HasDerivAt (fun z : ℂ => a*z) a a := by
    first | exact (hasDerivAt_id a).const_mul a | (have hsimpa_aux := (hasDerivAt_id a).const_mul a; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul a; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul a) | simpa only [mul_one] using (hasDerivAt_id a).const_mul a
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

private noncomputable def Aseries (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((-1:ℂ)^n*((2*n+1 : ℕ) : ℂ)^2*q^(2*n+1)/(1-q^(2*n+1)))

private noncomputable def Bseries (q : ℂ) : ℂ :=
  ∑' n : ℕ, (((n+1 : ℕ) : ℂ)^2*q^(n+1)/(1+q^(2*(n+1))))

private lemma Aextract (q : ℂ) (hq : ‖q‖ < 1) :
    W 2 q (Complex.I*q)-W 2 q (-Complex.I*q) = 2*Complex.I*Aseries q := by
  have hiq : ‖Complex.I*q‖ < 1 := by simpa [norm_mul, Complex.norm_I] using hq
  have hniq : ‖-Complex.I*q‖ < 1 := by simpa [norm_mul, Complex.norm_I] using hq
  rw [W2difference q _ _ hq hiq hniq]
  let f := fun n : ℕ => ((n+1 : ℕ) : ℂ)^2*
    ((Complex.I*q)^(n+1)-(-Complex.I*q)^(n+1))/(1-q^(n+1))
  have hf : Summable f := by
    apply ((W2summable q _ hq hiq).sub (W2summable q _ hq hniq)).congr
    intro n
    dsimp only [f]
    ring
  have hodd (n : ℕ) : f (2*n) =
      2*Complex.I*((-1:ℂ)^n*((2*n+1 : ℕ) : ℂ)^2*q^(2*n+1)/(1-q^(2*n+1))) := by
    have hI : Complex.I^(2*n+1) = (-1:ℂ)^n*Complex.I := by
      rw [pow_succ,pow_mul,Complex.I_sq]
    have hnI : (-Complex.I)^(2*n+1) = -((-1:ℂ)^n*Complex.I) := by
      rw [pow_succ,pow_mul,neg_sq,Complex.I_sq]
      ring
    dsimp only [f]
    rw [mul_pow,mul_pow,hI,hnI]
    ring
  have heven (n : ℕ) : f (2*n+1) = 0 := by
    dsimp only [f]
    rw [show 2*n+1+1=2*(n+1) by omega, mul_pow,mul_pow,
      pow_mul Complex.I, pow_mul (-Complex.I), neg_sq, sub_self]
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
  simp only [hodd, heven, tsum_zero, add_zero, tsum_mul_left, Aseries]

private lemma Bextract (q : ℂ) (hq : ‖q‖ < 1) :
    W 2 (q^4) q-W 2 (q^4) (q^3) = Bseries q := by
  have hq3 : ‖q^3‖ < 1 := by simpa using normPow_lt181 hq 2
  have hq4 : ‖q^4‖ < 1 := by simpa using normPow_lt181 hq 3
  rw [W2difference _ _ _ hq4 hq hq3]
  unfold Bseries
  apply tsum_congr
  intro n
  have h1 := den_ne181 (q^4) hq4 n
  have h2 : 1+q^(2*(n+1)) ≠ 0 := by
    intro he
    have h : q^(2*(n+1)) = -1 := by linear_combination he
    have ht : ‖q^(2*(n+1))‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h] at ht
    norm_num at ht
  have hq2n : q^(2*(n+1)) = (q^(n+1))^2 := by rw [← pow_mul,Nat.mul_comm]
  have hq3n : (q^3)^(n+1) = (q^(n+1))^3 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have hq4n : (q^4)^(n+1) = (q^(n+1))^4 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  rw [hq2n,hq3n,hq4n]
  rw [hq4n] at h1
  rw [hq2n] at h2
  field_simp [h1,h2] <;> ring

private lemma I_ne_zero' : (Complex.I : ℂ) ≠ 0 := by
  exact Complex.I_ne_zero

private lemma I_ne_one' : (Complex.I : ℂ) ≠ 1 := by
  intro h
  have hh := Complex.I_sq
  rw [h] at hh
  norm_num at hh

private lemma I_div (q : ℂ) : q/Complex.I = -Complex.I*q := by
  apply (div_eq_iff I_ne_zero').2
  calc
    _ = -(Complex.I^2)*q := by rw [Complex.I_sq]; ring
    _ = _ := by ring

private lemma pair_I (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPair212 q Complex.I = (1-Complex.I)*qPochhammerInf (-(q^2)) (q^2) := by
  unfold thetaPair212
  rw [poch_head212 q Complex.I hq,I_div]
  have h := qPochhammerInfinity_mul_neg (Complex.I*q) q hq
  rw [show (Complex.I*q)^2 = -(q^2) by rw [mul_pow,Complex.I_sq]; ring] at h
  change qPochhammerInf (Complex.I*q) q*qPochhammerInf (-(Complex.I*q)) q =
    qPochhammerInf (-(q^2)) (q^2) at h
  rw [show q*Complex.I=Complex.I*q by ring,
    show -Complex.I*q=-(Complex.I*q) by ring, mul_assoc,h]

/-- The A Lambert series is the product phi(q)^2 phi(-q)^4. -/
private lemma Aidentity (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    1-4*Aseries q = phi q^2*phi (-q)^4 := by
  let Q := q^2
  let F := qPochhammerInf q q
  let E := qPochhammerInf Q Q
  let a := qPochhammerInf q Q
  let c := qPochhammerInf (-q) Q
  let d := qPochhammerInf (-Q) Q
  let h := qPochhammerInf Q (Q^2)
  let g := qPochhammerInf (Q^2) (Q^2)
  let v := qPochhammerInf (-q) q
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hQ2 : ‖Q^2‖ < 1 := by simpa using normPow_lt181 hQ 1
  have hF : F ≠ 0 := P_ne q q hq hq
  have hE : E ≠ 0 := P_ne Q Q hQ hQ
  have ha : a ≠ 0 := P_ne Q q hQ hq
  have hc : c ≠ 0 := P_ne Q (-q) hQ (by simpa using hq)
  have hd : d ≠ 0 := P_ne Q (-Q) hQ (by simpa using hQ)
  have hg : g ≠ 0 := P_ne _ _ hQ2 hQ2
  have hv : v ≠ 0 := P_ne q (-q) hq (by simpa using hq)
  have hFE : F = a*E := by
    first | exact qPochhammerInfinity_even_odd q q hq
          | (have hsimpa_aux := qPochhammerInfinity_even_odd q q hq; simp only [F, a, E, Q, pow_two] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := qPochhammerInfinity_even_odd q q hq; simp only [F, a, E, Q, pow_two] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta F; simpa only [F, a, E, Q, pow_two] using qPochhammerInfinity_even_odd q q hq)
          | (delta a; simpa only [F, a, E, Q, pow_two] using qPochhammerInfinity_even_odd q q hq)
          | (delta E; simpa only [F, a, E, Q, pow_two] using qPochhammerInfinity_even_odd q q hq)
          | (delta Q; simpa only [F, a, E, Q, pow_two] using qPochhammerInfinity_even_odd q q hq)
          | (delta pow_two; simpa only [F, a, E, Q, pow_two] using qPochhammerInfinity_even_odd q q hq)
          | simpa only [F, a, E, Q, pow_two] using qPochhammerInfinity_even_odd q q hq
  have hFv : F*v=E := qPochhammerInfinity_mul_neg q q hq
  have hEg : E*d=g := qPochhammerInfinity_mul_neg Q Q hQ
  have hEh : E=h*g := by
    first | exact qPochhammerInfinity_even_odd Q Q hQ
          | (have hsimpa_aux := qPochhammerInfinity_even_odd Q Q hQ; simp only [E, h, g, pow_two] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := qPochhammerInfinity_even_odd Q Q hQ; simp only [E, h, g, pow_two] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta E; simpa only [E, h, g, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | (delta h; simpa only [E, h, g, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | (delta g; simpa only [E, h, g, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | (delta pow_two; simpa only [E, h, g, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | simpa only [E, h, g, pow_two] using qPochhammerInfinity_even_odd Q Q hQ
  have hac : a*c=h := qPochhammerInfinity_mul_neg q Q hQ
  have hunit : a*c*d=1 := by
    apply mul_right_cancel₀ hg
    calc
      _ = E*d := by rw [hEh, hac]; ring
      _ = g := hEg
      _ = _ := by ring
  have hphi : phi q=E*c^2 := by
    rw [phiProduct181 q hq0 hq,
      pair_half (q^2) (-q) (neg_ne_zero.mpr hq0) (by ring)]
  have hphin : phi (-q)=E*a^2 := by
    rw [phiProduct181 (-q) (neg_ne_zero.mpr hq0) (by simpa using hq),neg_sq,neg_neg,
      pair_half (q^2) q hq0 rfl]
  have hI : thetaPair212 q Complex.I = (1-Complex.I)*d := pair_I q hq
  have hminus : thetaPair212 q (-1)=2*v^2 := pair_at_neg_one q hq
  have hB : thetaPair212 q Complex.I ≠ 0 := by
    rw [hI]
    exact mul_ne_zero (sub_ne_zero.mpr I_ne_one'.symm) hd
  have hB2 : thetaPair212 q (Complex.I*Complex.I) ≠ 0 := by
    rw [← pow_two,Complex.I_sq,hminus]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv)
  have hz : ‖q*Complex.I‖ < 1 := by simpa [norm_mul,Complex.norm_I] using hq
  have hz' : ‖q/Complex.I‖ < 1 := by simpa [norm_div,Complex.norm_I] using hq
  have hL := Lhead q Complex.I hq hq0 I_ne_zero' I_ne_one' hz hz'
  have hN := LheadNear q Complex.I hq hq0 I_ne_zero' I_ne_one' hz hz'
  have hD := KheadDeriv q Complex.I hq hq0 I_ne_zero' I_ne_one' hz hz'
  have hh := Ksecond q Complex.I _ hq hq0 I_ne_zero' hB hB2 hL.differentiableAt hN hD
  change Complex.I*((1+Complex.I)/(1-Complex.I)^3+
    (W 2 q (q*Complex.I)-W 2 q (q/Complex.I))/Complex.I) =
    F^6*Complex.I*thetaPair212 q (Complex.I*Complex.I)/(thetaPair212 q Complex.I)^4 at hh
  rw [I_div q,show q*Complex.I=Complex.I*q by ring,Aextract q hq,
    show Complex.I*Complex.I = -1 by rw [← pow_two,Complex.I_sq],hI,hminus] at hh
  have hhead : Complex.I*((1+Complex.I)/(1-Complex.I)^3+
      (2*Complex.I*Aseries q)/Complex.I) = -Complex.I/2+2*Complex.I*Aseries q := by
    have h1 : (1-Complex.I)^3 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr I_ne_one'.symm)
    have hcube : (1-Complex.I)^3 = -2-2*Complex.I := by
      linear_combination (3-Complex.I)*Complex.I_sq
    have hterm : (1+Complex.I)/(1-Complex.I)^3 = -(1:ℂ)/2 := by
      apply (div_eq_iff h1).2
      rw [hcube]
      ring
    rw [hterm]
    field_simp [I_ne_zero'] <;> ring
  have hfour : (1-Complex.I)^4 = -4 := by
    have hi := Complex.I_sq
    calc
      _ = ((1-Complex.I)^2)^2 := by ring
      _ = (-2*Complex.I)^2 := by
        congr 1
        linear_combination hi
      _ = _ := by rw [mul_pow,Complex.I_sq]; norm_num
  rw [hhead, show ((1-Complex.I)*d)^4 = -4*d^4 by rw [mul_pow,hfour]] at hh
  have hmain : 1-4*Aseries q = F^6*v^2/d^4 := by
    have hh' : -Complex.I/2+2*Complex.I*Aseries q = F^6*Complex.I*(2*v^2)/(-4*d^4) := hh
    calc
      _ = 2*Complex.I*(-Complex.I/2+2*Complex.I*Aseries q) := by
        linear_combination (1-4*Aseries q)*Complex.I_sq
      _ = _ := by
        rw [hh']
        calc
          _ = -(Complex.I^2)*(F^6*v^2/d^4) := by field_simp [hd] <;> ring
          _ = _ := by rw [Complex.I_sq]; ring
  have hdInv : d⁻¹ = a*c := by
    rw [inv_eq_one_div]
    exact (div_eq_iff hd).2 hunit.symm
  calc
    _ = F^6*v^2/d^4 := hmain
    _ = F^4*E^2*(d⁻¹)^4 := by
      rw [← hFv, mul_pow, div_eq_mul_inv, inv_pow]
      ring
    _ = _ := by
      rw [hdInv,hFE,hphi,hphin]
      ring

/-- The difference of the three half-period derivative identities gives
the quartic relation in the precise form needed here. -/
private lemma halfDiff (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    K (q^2) q-K (q^2) (-q) = (phi q^4-phi (-q)^4)/4 := by
  let Q := q^2
  let B := thetaPair212 Q
  let E := qPochhammerInf Q Q
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hQ0 : Q ≠ 0 := pow_ne_zero _ hq0
  obtain ⟨hm,hp,hn,hprod⟩ := halfPeriods181 q hq0 hq
  change B (-1) ≠ 0 at hm
  change B q ≠ 0 at hp
  change B (-q) ≠ 0 at hn
  change B (-1)*B q*B (-q)=2 at hprod
  have hlm := (thetaLogDeriv_neg181 Q hQ0 hQ).differentiableAt
  have hlp : DifferentiableAt ℂ (thetaLog212 Q) q :=
    (thetaLogDeriv_q181 q hq0 hq).differentiableAt
  have hln : DifferentiableAt ℂ (thetaLog212 Q) (-q) := by
    simpa only [Q,neg_sq] using
      (thetaLogDeriv_q181 (-q) (neg_ne_zero.mpr hq0) (by simpa using hq)).differentiableAt
  have h1 := Kdiff Q (-1) q hQ hQ0 (by norm_num) hq0 hm hp
    (by simpa only [neg_one_mul] using hn) hlm hlp
  have h2 := Kdiff Q (-1) (-q) hQ hQ0 (by norm_num) (neg_ne_zero.mpr hq0) hm hn
    (by simpa only [neg_one_mul,neg_neg] using hp) hlm hln
  change K Q (-1)-K Q q =
    -E^4*B ((-1:ℂ)⁻¹*q)*B ((-1:ℂ)*q)/(B ((-1:ℂ)⁻¹)*B (-1)*(B q)^2) at h1
  change K Q (-1)-K Q (-q) =
    -E^4*B ((-1:ℂ)⁻¹*(-q))*B ((-1:ℂ)*(-q))/
      (B ((-1:ℂ)⁻¹)*B (-1)*(B (-q))^2) at h2
  simp only [inv_neg,inv_one,neg_one_mul,neg_neg] at h1 h2
  have hphi : phi q=E*B (-q) := phiProduct181 q hq0 hq
  have hphin : phi (-q)=E*B q := by
    simpa only [Q,B,E,neg_sq,neg_neg] using
      phiProduct181 (-q) (neg_ne_zero.mpr hq0) (by simpa using hq)
  have hp4 : K Q (-1)-K Q q=-(phi q)^4/4 := by
    rw [h1,hphi]
    have hs : B (-1)^2*B q^2*B (-q)^2=4 := by
      calc
        _ = (B (-1)*B q*B (-q))^2 := by ring
        _ = _ := by rw [hprod]; norm_num
    field_simp [hm,hp] <;> linear_combination (E^4)*hs
  have hn4 : K Q (-1)-K Q (-q)=-(phi (-q))^4/4 := by
    rw [h2,hphin]
    have hs : B (-1)^2*B (-q)^2*B q^2=4 := by
      calc
        _ = (B (-1)*B q*B (-q))^2 := by ring
        _ = _ := by rw [hprod]; norm_num
    field_simp [hm,hn] <;> linear_combination (E^4)*hs
  linear_combination hn4-hp4

private lemma Bidentity (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    16*Bseries q = phi q^2*(phi q^4-phi (-q)^4) := by
  let Q := q^2
  let T := Q^2
  let B := thetaPair212 Q
  let E := qPochhammerInf Q Q
  let a := qPochhammerInf q Q
  let c := qPochhammerInf (-q) Q
  let d := qPochhammerInf (-Q) Q
  let h := qPochhammerInf Q T
  let g := qPochhammerInf T T
  have hQ : ‖Q‖ < 1 := by simpa [Q] using normPow_lt181 hq 1
  have hQ0 : Q ≠ 0 := pow_ne_zero _ hq0
  have hT : ‖T‖ < 1 := by simpa [T] using normPow_lt181 hQ 1
  have hT0 : T ≠ 0 := pow_ne_zero _ hQ0
  have hq3 : ‖q^3‖ < 1 := by simpa using normPow_lt181 hq 2
  have ha : a ≠ 0 := P_ne Q q hQ hq
  have hc : c ≠ 0 := P_ne Q (-q) hQ (by simpa using hq)
  have hh : h ≠ 0 := P_ne T Q hT hQ
  have hEg : E*d=g := qPochhammerInfinity_mul_neg Q Q hQ
  have hEh : E=h*g := by
    first | exact qPochhammerInfinity_even_odd Q Q hQ
          | (have hsimpa_aux := qPochhammerInfinity_even_odd Q Q hQ; simp only [E, h, g, T, pow_two] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := qPochhammerInfinity_even_odd Q Q hQ; simp only [E, h, g, T, pow_two] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta E; simpa only [E, h, g, T, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | (delta h; simpa only [E, h, g, T, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | (delta g; simpa only [E, h, g, T, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | (delta T; simpa only [E, h, g, T, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | (delta pow_two; simpa only [E, h, g, T, pow_two] using qPochhammerInfinity_even_odd Q Q hQ)
          | simpa only [E, h, g, T, pow_two] using qPochhammerInfinity_even_odd Q Q hQ
  have hBa : B q=a^2 := pair_half Q q hq0 rfl
  have hBc : B (-q)=c^2 := pair_half Q (-q) (neg_ne_zero.mpr hq0) (by dsimp [Q]; ring)
  have hBd : B (-1)=2*d^2 := pair_at_neg_one Q hQ
  have hdiv : T/q=q^3 := by dsimp [T,Q]; field_simp [hq0] <;> ring
  have hTa : thetaPair212 T q=a := by
    unfold thetaPair212
    rw [hdiv]
    have he := qPochhammerInfinity_even_odd q Q hQ
    have he' : q*Q=q^3 := by dsimp [Q]; ring
    rw [he'] at he
    exact he.symm
  have hTh : thetaPair212 T (q*q)=h^2 := by
    rw [show q*q=Q by dsimp [Q]; ring]
    exact pair_half T Q hQ0 rfl
  have hL := Ldisk T q hT hT0 hq0 hq (by rw [hdiv]; exact hq3)
  have hN := LdiskNear T q hT hT0 hq0 hq (by rw [hdiv]; exact hq3)
  have hD := KdiskDeriv T q hT hT0 hq0 hq (by rw [hdiv]; exact hq3)
  have ht := Ksecond T q _ hT hT0 hq0 (by rw [hTa]; exact ha)
    (by rw [hTh]; exact pow_ne_zero _ hh) hL.differentiableAt hN hD
  rw [hdiv,hTa,hTh] at ht
  have ht4 : T=q^4 := by dsimp [T,Q]; ring
  have ht' : Bseries q=g^6*q*h^2/a^4 := by
    change q*((W 2 T q-W 2 T (q^3))/q)=g^6*q*h^2/a^4 at ht
    rw [ht4,Bextract q hq] at ht
    calc
      Bseries q = q*(Bseries q/q) := by field_simp [hq0]
      _ = _ := ht
  obtain ⟨hm,hp,hn,_⟩ := halfPeriods181 q hq0 hq
  change B (-1) ≠ 0 at hm
  change B q ≠ 0 at hp
  change B (-q) ≠ 0 at hn
  have hshift : B (-Q)=B (-1) := by
    have he := thetaPair_shift212 Q (-1) hQ hQ0 (by norm_num)
    simpa only [mul_neg,mul_one,div_neg,div_one,neg_neg] using he
  have hqneg : q*(-q) = -Q := by dsimp [Q]; ring
  have hLq : DifferentiableAt ℂ (thetaLog212 Q) q :=
    (thetaLogDeriv_q181 q hq0 hq).differentiableAt
  have hLnq : DifferentiableAt ℂ (thetaLog212 Q) (-q) := by
    simpa only [Q,neg_sq] using
      (thetaLogDeriv_q181 (-q) (neg_ne_zero.mpr hq0) (by simpa using hq)).differentiableAt
  have hk := Kdiff Q q (-q) hQ hQ0 hq0 (neg_ne_zero.mpr hq0) hp hn
    (by change B (q*(-q)) ≠ 0; rw [hqneg,hshift]; exact hm) hLq hLnq
  change K Q q-K Q (-q)= -E^4*B (q⁻¹*(-q))*B (q*(-q))/
    (B q⁻¹*B q*(B (-q))^2) at hk
  rw [show q⁻¹*(-q) = -1 by rw [mul_neg,inv_mul_cancel₀ hq0],
    hqneg,hshift,show B q⁻¹ = -B q/q from pairInv Q q hQ hQ0 hq0,hBa,hBc,hBd] at hk
  have hphi : phi q=E*c^2 := by
    rw [phiProduct181 q hq0 hq]
    change E*B (-q)=E*c^2
    rw [hBc]
  have hk' : K Q q-K Q (-q)=4*q*g^4/(a^4*c^4) := by
    rw [hk,← hEg]
    field_simp [hq0,ha,hc] <;> ring
  have hdiff := halfDiff q hq hq0
  change K Q q-K Q (-q)=(phi q^4-phi (-q)^4)/4 at hdiff
  have hdiff' : phi q^4-phi (-q)^4=4*(K Q q-K Q (-q)) := by
    linear_combination -4*hdiff
  rw [hdiff',hk',hphi,ht',hEh]
  field_simp [ha,hc] <;> ring


/-- Entry 18.2.2: `entry02` holds for all parameters. -/
theorem entry_18_2_2 (q : ℂ) : RNotes.PartI.Chapter18.entry02 q := by
  unfold entry02
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    have hphi : phi 0 = 1 := by
      unfold phi
      rw [tsum_eq_single (0:ℤ)]
      · norm_num
      · intro n hn
        simp [zero_zpow,pow_ne_zero 2 hn]
    rw [hphi]
    simp [pow_succ,show ∀ n : ℕ, 2*n+1≠0 by omega]
  · have ha := Aidentity q hq hq0
    have hb := Bidentity q hq hq0
    change phi q^6 = 1-4*(∑' n : ℕ, ((-1:ℂ)^n*
      (2*n+1 : ℕ)^2*q^(2*n+1)/(1-q^(2*n+1))))+
      16*(∑' n : ℕ, ((n+1 : ℕ)^2*q^(n+1)/(1+q^(2*(n+1)))))
    have hA : Aseries q = ∑' n : ℕ, ((-1:ℂ)^n*
        (2*n+1 : ℕ)^2*q^(2*n+1)/(1-q^(2*n+1))) := by
      unfold Aseries
      apply tsum_congr
      intro n
      push_cast
      ring
    have hB : Bseries q = ∑' n : ℕ, ((n+1 : ℕ)^2*q^(n+1)/(1+q^(2*(n+1)))) := by
      unfold Bseries
      apply tsum_congr
      intro n
      push_cast
      ring
    rw [← hA,← hB]
    linear_combination -ha-hb

end RNotes.PartI.Chapter18.Entry_18_2_2


