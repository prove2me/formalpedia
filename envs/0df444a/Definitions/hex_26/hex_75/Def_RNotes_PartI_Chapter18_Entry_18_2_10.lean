-- Prove2me | Definitions.hex_26.hex_75.Def_RNotes_PartI_Chapter18_Entry_18_2_10
-- name    : RNotes_PartI_Chapter18_Entry_18_2_10
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T15:29:14.722144+00:00
-- url     : https://prove2.me/theorems/2675c809-2c1d-50b8-9ccb-215af77571c9
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_10
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_10` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 80 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_10 of the rnote repository at 1c2af71d.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Definitions.hex_26.hex_23.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAnalytic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib
import Definitions.hex_61.hex_0d.Def_RNotes_PartI_Chapter18_Entry_18_2_8
import Definitions.hex_1b.hex_ac.Def_RNotes_PartI_Chapter18_Entry_18_2_20
import Definitions.hex_e0.hex_ae.Def_RNotes_PartI_Chapter18_Entry_18_2_21

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.10

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.10.
The statement is the proposition `RNotes.PartI.Chapter18.entry10` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_10

open RNotes RNotes.PartI.Chapter18

open Filter
open scoped Topology BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup
open RNotes.PartII.Chapter01.QPochhammerLogDerivative

-- Analytic lemmas copied from Entry 18.2.2 at the pinned revision.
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

private lemma W2difference (Q z w : ℂ) (hQ : ‖Q‖ < 1)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    W 2 Q z-W 2 Q w =
      ∑' n : ℕ, (((n+1 : ℕ) : ℂ)^2*(z^(n+1)-w^(n+1))/(1-Q^(n+1))) := by
  unfold W
  rw [← (W2summable Q z hQ hz).tsum_sub (W2summable Q w hQ hw)]
  apply tsum_congr
  intro n
  ring

-- Product splitting and third roots copied from Entries 18.2.21 and 18.2.20.
private noncomputable abbrev qp (z Q : ℂ) : ℂ := qPochhammerInfinity z Q

private theorem powDisk (Q : ℂ) (hQ : ‖Q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : ‖Q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg Q) hQ hk

private def modThree : Fin 3 × ℕ ≃ ℕ where
  toFun x := 3*x.2+x.1.val
  invFun n := (⟨n%3,Nat.mod_lt _ (by decide)⟩,n/3)
  left_inv x := by
    rcases x with ⟨i,n⟩
    have hi := i.isLt
    apply Prod.ext
    · apply Fin.ext
      change (3*n+i.val)%3=i.val
      omega
    · change (3*n+i.val)/3=n
      omega
  right_inv n := by
    change 3*(n/3)+n%3=n
    omega

private theorem qp_split3 (a Q : ℂ) (hQ : ‖Q‖ < 1) :
    qp a Q = ∏ i : Fin 3, qp (a*Q^i.val) (Q^3) := by
  let f := qPochhammerFactor a Q
  have hm : Multipliable (fun x : Fin 3 × ℕ => f (modThree x)) :=
    (modThree.multipliable_iff (f := f)).mpr (qPochhammer_converges a Q hQ).multipliable
  have hrow (i : Fin 3) :
      (fun n : ℕ => f (modThree (i,n))) =
        qPochhammerFactor (a*Q^i.val) (Q^3) := by
    funext n
    simp only [f,modThree,Equiv.coe_fn_mk,qPochhammerFactor,pow_add,pow_mul]
    ring
  have hQ3 := powDisk Q hQ 3 (by decide)
  have hrows (i : Fin 3) : Multipliable (fun n : ℕ => f (modThree (i,n))) := by
    rw [hrow]
    exact (qPochhammer_converges _ _ hQ3).multipliable
  calc
    qp a Q = ∏' x : Fin 3 × ℕ, f (modThree x) :=
      (modThree.tprod_eq f).symm
    _ = ∏' i : Fin 3, ∏' n : ℕ, f (modThree (i,n)) :=
      hm.tprod_prod' hrows
    _ = ∏' i : Fin 3, qp (a*Q^i.val) (Q^3) := by
      apply tprod_congr
      intro i
      rw [hrow]
      rfl
    _ = _ := by rw [tprod_fintype]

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
    qp a Q * qp (w * a) Q * qp (v * a) Q = qp (a ^ 3) (Q ^ 3) := by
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


private lemma inverse_root (w v : ℂ) (hp : w*v=1) : w ≠ 0 ∧ v ≠ 0 ∧ w⁻¹=v := by
  have hw : w ≠ 0 := by intro h; simp [h] at hp
  have hv : v ≠ 0 := by intro h; simp [h] at hp
  refine ⟨hw,hv,?_⟩
  rw [inv_eq_one_div]
  apply (div_eq_iff hw).2
  rw [mul_comm,hp]

private lemma q_div_root (q w v : ℂ) (hp : w*v=1) : q/w=v*q := by
  obtain ⟨hw,hv,hi⟩ := inverse_root w v hp
  rw [div_eq_mul_inv,hi,mul_comm]

private lemma q_div_root_mul (q w v z : ℂ) (hp : w*v=1) :
    q/(w*z)=v*(q/z) := by
  obtain ⟨hw,hv,hi⟩ := inverse_root w v hp
  simp only [div_eq_mul_inv,mul_inv_rev,hi]
  ring

private lemma root_squares (w v : ℂ) (hs : w+v = -1) (hp : w*v=1) :
    w^2=v ∧ v^2=w ∧ w^3=1 ∧ v^3=1 := by
  have hw2 : w^2+w+1=0 := by linear_combination w*hs-hp
  have hv2 : v^2+v+1=0 := by linear_combination v*hs-hp
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination hw2-hs
  · linear_combination hv2-hs
  · linear_combination (w-1)*hw2
  · linear_combination (v-1)*hv2

private lemma root_ne_one (w v : ℂ) (hs : w+v = -1) (hp : w*v=1) : w ≠ 1 := by
  intro h
  rw [h] at hs hp
  simp only [one_mul] at hp
  rw [hp] at hs
  norm_num at hs


private lemma pair_root (q w v : ℂ) (hq : ‖q‖<1) (hp : w*v=1) :
    thetaPair212 q w = (1-w)*qp (w*q) q*qp (v*q) q := by
  change qPochhammerInfinity w q*qPochhammerInfinity (q/w) q =
    (1-w)*qPochhammerInfinity (w*q) q*qPochhammerInfinity (v*q) q
  rw [qPochhammerInfinity_one_step w q hq,q_div_root q w v hp]


private lemma pow_mod_three (a : ℂ) (ha : a^3=1) (n : ℕ) : a^n=a^(n%3) := by
  calc
    _ = a^(n%3+3*(n/3)) := by congr 1; omega
    _ = _ := by rw [pow_add,pow_mul,ha,one_pow,mul_one]


private noncomputable def E (q : ℂ) : ℂ := qp q q

private noncomputable def b (q : ℂ) : ℂ := E q ^ 3 / E (q^3)

private noncomputable def c3 (q : ℂ) : ℂ := 3*q*E (q^9)^3 / E (q^3)

private noncomputable def S0 (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((chi3 (n+1) : ℂ)*q^(n+1)/(1-q^(n+1)))

private noncomputable def C10 (q : ℂ) : ℂ :=
  ∑' n : ℕ, ((chi3 (n+1) : ℂ)*((n+1 : ℕ) : ℂ)^2*q^(n+1)/(1-q^(n+1)))

private noncomputable def D10 (q : ℂ) : ℂ :=
  ∑' n : ℕ, (((n+1 : ℕ) : ℂ)^2*q^(n+1)/(1+q^(n+1)+q^(2*(n+1))))

private lemma E_ne (q : ℂ) (hq : ‖q‖ < 1) : E q ≠ 0 := by
  exact poch_ne181 q q hq hq

private lemma E_split (q : ℂ) (hq : ‖q‖ < 1) :
    E q = qp q (q^3)*qp (q^2) (q^3)*E (q^3) := by
  rw [show E q = qp q q from rfl, qp_split3 q q hq]
  have he (i : Fin 3) : qp (q*q^i.val) (q^3) = qp (q^(i.val+1)) (q^3) := by
    congr 1
    rw [pow_succ]
    ring
  simp_rw [he]
  norm_num [Fin.prod_univ_succ, E] <;> ring

private lemma root_char (w v : ℂ) (hs : w+v = -1) (hp : w*v=1) (n : ℕ) :
    w^n-v^n = (w-v)*(chi3 n : ℂ) := by
  obtain ⟨hw2,hv2,hw3,hv3⟩ := root_squares w v hs hp
  rw [pow_mod_three w hw3, pow_mod_three v hv3]
  have hn : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rcases hn with hn|hn|hn
  · simp [chi3,hn]
  · simp [chi3,hn]
  · simp [chi3,hn,hw2,hv2] <;> ring

private lemma root_W2 (q w v : ℂ) (hq : ‖q‖ < 1)
    (hs : w+v = -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1) :
    W 2 q (w*q)-W 2 q (v*q) = (w-v)*C10 q := by
  have hwq : ‖w*q‖ < 1 := by simpa [norm_mul,hw] using hq
  have hvq : ‖v*q‖ < 1 := by simpa [norm_mul,hv] using hq
  rw [W2difference q _ _ hq hwq hvq]
  unfold C10
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_pow,mul_pow,← sub_mul,root_char w v hs hp (n+1)]
  ring

private lemma disk_W2 (q : ℂ) (hq : ‖q‖ < 1) :
    W 2 (q^3) q-W 2 (q^3) (q^2) = D10 q := by
  have hq2 := powDisk q hq 2 (by decide)
  have hq3 := powDisk q hq 3 (by decide)
  rw [W2difference _ _ _ hq3 hq hq2]
  unfold D10
  apply tsum_congr
  intro n
  have h2 : (q^2)^(n+1) = (q^(n+1))^2 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have h3 : (q^3)^(n+1) = (q^(n+1))^3 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
  have h2' : q^(2*(n+1)) = (q^(n+1))^2 := by rw [← pow_mul,Nat.mul_comm]
  have hn := den_ne181 (q^3) hq3 n
  rw [h3] at hn
  have hn' : 1+q^(n+1)+(q^(n+1))^2 ≠ 0 := by
    intro hz
    have he : (1-q^(n+1))*(1+q^(n+1)+(q^(n+1))^2) =
        1-(q^(n+1))^3 := by ring
    rw [hz,mul_zero] at he
    exact hn he.symm
  rw [h2,h3,h2']
  field_simp [hn,hn'] <;> ring

/- The third-root specialization of the differentiated theta addition formula. -/
private lemma b_cube (q w v : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hs : w+v = -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1) :
    b q ^ 3 = 1-9*C10 q := by
  obtain ⟨hw0,hv0,hi⟩ := inverse_root w v hp
  obtain ⟨hw2,hv2,hw3,hv3⟩ := root_squares w v hs hp
  have hw1 := root_ne_one w v hs hp
  have h1 : 1-w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have hE := E_ne q hq
  have hq3 := powDisk q hq 3 (by decide)
  have hE3 := E_ne (q^3) hq3
  have hprod := cubic_product q q w v hq hs hp
  change E q*qp (w*q) q*qp (v*q) q = E (q^3) at hprod
  have hpp : qp (w*q) q*qp (v*q) q = E (q^3)/E q := by
    apply (eq_div_iff hE).2
    calc
      _ = E q*qp (w*q) q*qp (v*q) q := by ring
      _ = _ := hprod
  have hpair : thetaPair212 q w = (1-w)*(E (q^3)/E q) := by
    rw [pair_root q w v hq hp,mul_assoc,hpp]
  have hB : thetaPair212 q w ≠ 0 := by
    rw [hpair]
    exact mul_ne_zero h1 (div_ne_zero hE3 hE)
  have hwi : w*w=w⁻¹ := by rw [← pow_two,hw2,hi]
  have hB2 : thetaPair212 q (w*w) ≠ 0 := by
    rw [hwi,pairInv q w hq hq0 hw0]
    exact div_ne_zero (neg_ne_zero.mpr hB) hw0
  have hz : ‖q*w‖ < 1 := by simpa [norm_mul,hw] using hq
  have hz' : ‖q/w‖ < 1 := by
    rw [q_div_root q w v hp]
    simpa [norm_mul,hv] using hq
  have hD := KheadDeriv q w hq hq0 hw0 hw1 hz hz'
  have hh := Ksecond q w _ hq hq0 hw0 hB hB2
    (Lhead q w hq hq0 hw0 hw1 hz hz').differentiableAt
    (LheadNear q w hq hq0 hw0 hw1 hz hz') hD
  change w*((1+w)/(1-w)^3+(W 2 q (q*w)-W 2 q (q/w))/w) =
    E q^6*w*thetaPair212 q (w*w)/(thetaPair212 q w)^4 at hh
  rw [show q*w=w*q by ring,q_div_root q w v hp,root_W2 q w v hq hs hp hw hv,
    hwi,pairInv q w hq hq0 hw0,hpair] at hh
  have hhead : w*(1+w) = -1 := by linear_combination hw2+hs
  have hcube0 : (1-w)^3 = -3*(w-v) := by linear_combination 3*hw2-hw3
  have hsq : (w-v)^2 = -3 := by
    calc
      _ = (w+v)^2-4*(w*v) := by ring
      _ = _ := by rw [hs,hp]; norm_num
  have hcube : (1-w)^3*(w-v) = 9 := by
    rw [hcube0]
    calc
      _ = -3*(w-v)^2 := by ring
      _ = _ := by rw [hsq]; norm_num
  have hl : w*((1+w)/(1-w)^3+((w-v)*C10 q)/w) =
      -1/(1-w)^3+(w-v)*C10 q := by
    calc
      _ = w*(1+w)/(1-w)^3+(w-v)*C10 q := by field_simp [hw0,h1] <;> ring
      _ = _ := by rw [hhead]
  have hr : E q^6*w*(-((1-w)*(E (q^3)/E q))/w)/
      ((1-w)*(E (q^3)/E q))^4 = -(b q)^3/(1-w)^3 := by
    unfold b
    field_simp [hE,hE3,hw0,h1] <;> ring
  rw [hl,hr] at hh
  have h := congrArg (fun x : ℂ => (1-w)^3*x) hh
  change (1-w)^3*(-1/(1-w)^3+(w-v)*C10 q) =
    (1-w)^3*(-(b q)^3/(1-w)^3) at h
  have hleft : (1-w)^3*(-1/(1-w)^3+(w-v)*C10 q) = -1+9*C10 q := by
    calc
      _ = -1+((1-w)^3*(w-v))*C10 q := by field_simp [h1] <;> ring
      _ = _ := by rw [hcube]
  have hright : (1-w)^3*(-(b q)^3/(1-w)^3) = -(b q)^3 := by
    field_simp [h1]
  rw [hleft,hright] at h
  linear_combination h

/- The same formula at the interior point q of the annulus with base q^3. -/
private lemma d_cube (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    D10 q = q*E (q^3)^9/E q^3 := by
  have hq2 := powDisk q hq 2 (by decide)
  have hq3 := powDisk q hq 3 (by decide)
  have hq30 : q^3 ≠ 0 := pow_ne_zero _ hq0
  have hE := E_ne q hq
  have hE3 := E_ne (q^3) hq3
  have hqa : q^3/q=q^2 := by field_simp [hq0] <;> ring
  have hqa2 : q^3/(q*q)=q := by field_simp [hq0] <;> ring
  have hp : thetaPair212 (q^3) q = E q/E (q^3) := by
    change qp q (q^3)*qp (q^3/q) (q^3) = _
    rw [hqa]
    exact (eq_div_iff hE3).2 (E_split q hq).symm
  have hp2 : thetaPair212 (q^3) (q*q) = thetaPair212 (q^3) q := by
    change qp (q*q) (q^3)*qp (q^3/(q*q)) (q^3) =
      qp q (q^3)*qp (q^3/q) (q^3)
    rw [hqa,hqa2,← pow_two]
    ring
  have hB : thetaPair212 (q^3) q ≠ 0 := by
    rw [hp]
    exact div_ne_zero hE hE3
  have hB2 : thetaPair212 (q^3) (q*q) ≠ 0 := by rw [hp2]; exact hB
  have hz' : ‖q^3/q‖ < 1 := by rw [hqa]; exact hq2
  have hh := Ksecond (q^3) q _ hq3 hq30 hq0 hB hB2
    (Ldisk (q^3) q hq3 hq30 hq0 hq hz').differentiableAt
    (LdiskNear (q^3) q hq3 hq30 hq0 hq hz')
    (KdiskDeriv (q^3) q hq3 hq30 hq0 hq hz')
  change q*((W 2 (q^3) q-W 2 (q^3) (q^3/q))/q) =
    E (q^3)^6*q*thetaPair212 (q^3) (q*q)/(thetaPair212 (q^3) q)^4 at hh
  rw [hqa,hp2,hp,disk_W2 q hq] at hh
  have hl : q*(D10 q/q)=D10 q := by field_simp [hq0]
  rw [hl] at hh
  calc
    _ = _ := hh
    _ = _ := by field_simp [hE,hE3] <;> ring

/- The two already established unweighted Lambert identities give both
   the difference a(q)-a(q^3) and the Euler product b(q). -/
private lemma a_b_c (q : ℂ) (hq : ‖q‖ < 1) :
    cubicA q = cubicA (q^3)+2*c3 q ∧ b q = cubicA (q^3)-c3 q := by
  have hq3 := powDisk q hq 3 (by decide)
  have hA := Entry_18_2_8.entry_18_2_8 q hq
  have hA3 := Entry_18_2_8.entry_18_2_8 (q^3) hq3
  change cubicA q = 1+6*S0 q at hA
  change cubicA (q^3) = 1+6*S0 (q^3) at hA3
  have hB := Entry_18_2_20.entry_18_2_20 q hq
  have hC := Entry_18_2_21.entry_18_2_21 q hq
  have hs3 : (∑' n : ℕ, ((chi3 (n+1):ℂ)*q^(3*(n+1))/(1-q^(3*(n+1))))) =
      S0 (q^3) := by
    unfold S0
    simp only [pow_mul]
  change b q = 1-3*S0 q+9*(∑' n : ℕ,
    ((chi3 (n+1):ℂ)*q^(3*(n+1))/(1-q^(3*(n+1))))) at hB
  change q*E (q^9)^3/E (q^3) = S0 q-(∑' n : ℕ,
    ((chi3 (n+1):ℂ)*q^(3*(n+1))/(1-q^(3*(n+1))))) at hC
  rw [hs3] at hB hC
  have hc : c3 q = 3*(S0 q-S0 (q^3)) := by
    unfold c3
    rw [show 3*q*E (q^9)^3/E (q^3) = 3*(q*E (q^9)^3/E (q^3)) by ring,hC]
  constructor
  · rw [hA,hA3,hc]
    ring
  · rw [hB,hA3,hc]
    ring

private lemma twist3 (q w : ℂ) (hw : w^3=1) : (w*q)^3=q^3 := by
  rw [mul_pow,hw,one_mul]

private lemma twist9 (q w : ℂ) (hw : w^3=1) : (w*q)^9=q^9 := by
  calc
    _ = ((w*q)^3)^3 := by ring
    _ = (q^3)^3 := by rw [twist3 q w hw]
    _ = _ := by ring

private lemma c3_twist (q w : ℂ) (hw : w^3=1) : c3 (w*q)=w*c3 q := by
  unfold c3
  rw [twist3 q w hw,twist9 q w hw]
  ring

private lemma E_twist_prod (q w v : ℂ) (hq : ‖q‖ < 1)
    (hs : w+v = -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1) :
    E q*E (w*q)*E (v*q)*E (q^9) = E (q^3)^4 := by
  obtain ⟨hw2,hv2,hw3,hv3⟩ := root_squares w v hs hp
  have hwq : ‖w*q‖ < 1 := by simpa [norm_mul,hw] using hq
  have hvq : ‖v*q‖ < 1 := by simpa [norm_mul,hv] using hq
  have hq3 := powDisk q hq 3 (by decide)
  have hs3 := E_split (q^3) hq3
  rw [show (q^3)^2=q^6 by ring,show (q^3)^3=q^9 by ring] at hs3
  calc
    _ = (qp q (q^3)*qp (w*q) (q^3)*qp (v*q) (q^3))*
        (qp (q^2) (q^3)*qp (w*q^2) (q^3)*qp (v*q^2) (q^3))*
        E (q^3)^3*E (q^9) := by
          rw [E_split q hq,E_split (w*q) hwq,E_split (v*q) hvq,
            twist3 q w hw3,twist3 q v hv3,
            show (w*q)^2=v*q^2 by rw [mul_pow,hw2],
            show (v*q)^2=w*q^2 by rw [mul_pow,hv2]]
          ring
    _ = (qp (q^3) (q^9)*qp (q^6) (q^9)*E (q^9))*E (q^3)^3 := by
      rw [cubic_product q (q^3) w v hq3 hs hp,
        cubic_product (q^2) (q^3) w v hq3 hs hp,
        show (q^3)^3=q^9 by ring,show (q^2)^3=q^6 by ring]
      ring
    _ = _ := by rw [← hs3]; ring

private lemma cubic_identity (q w v : ℂ) (hq : ‖q‖ < 1)
    (hs : w+v = -1) (hp : w*v=1) (hw : ‖w‖=1) (hv : ‖v‖=1) :
    cubicA q ^ 3 = b q ^ 3+27*(q*E (q^3)^9/E q^3) := by
  obtain ⟨hw2,hv2,hw3,hv3⟩ := root_squares w v hs hp
  have hwq : ‖w*q‖ < 1 := by simpa [norm_mul,hw] using hq
  have hvq : ‖v*q‖ < 1 := by simpa [norm_mul,hv] using hq
  obtain ⟨ha,hb⟩ := a_b_c q hq
  have hbw := (a_b_c (w*q) hwq).2
  have hbv := (a_b_c (v*q) hvq).2
  rw [twist3 q w hw3,c3_twist q w hw3] at hbw
  rw [twist3 q v hv3,c3_twist q v hv3] at hbv
  have hE := E_ne q hq
  have hE3 := E_ne (q^3) (powDisk q hq 3 (by decide))
  have hE9 := E_ne (q^9) (powDisk q hq 9 (by decide))
  have hprod := E_twist_prod q w v hq hs hp hw hv
  have hpair : E (w*q)*E (v*q) = E (q^3)^4/(E q*E (q^9)) := by
    apply (eq_div_iff (mul_ne_zero hE hE9)).2
    calc
      _ = E q*E (w*q)*E (v*q)*E (q^9) := by ring
      _ = _ := hprod
  have hbp : b (w*q)*b (v*q) = E (q^3)^10/(E (q^9)^3*E q^3) := by
    calc
      _ = (E (w*q)*E (v*q))^3/E (q^3)^2 := by
        unfold b
        rw [twist3 q w hw3,twist3 q v hv3]
        ring
      _ = _ := by rw [hpair]; field_simp [hE,hE3,hE9] <;> ring
  calc
    _ = b q^3+9*c3 q*(b (w*q)*b (v*q)) := by
      rw [ha,hb,hbw,hbv]
      have hm : (cubicA (q^3)-w*c3 q)*(cubicA (q^3)-v*c3 q) =
          cubicA (q^3)^2+cubicA (q^3)*c3 q+c3 q^2 := by
        calc
          _ = cubicA (q^3)^2-(w+v)*cubicA (q^3)*c3 q+
              (w*v)*c3 q^2 := by ring
          _ = _ := by rw [hs,hp]; ring
      rw [hm]
      ring
    _ = _ := by
      rw [hbp]
      unfold c3
      field_simp [hE,hE3,hE9] <;> ring

/-- Entry 18.2.10: `entry10` holds for all parameters. -/
theorem entry_18_2_10 (q : ℂ) : RNotes.PartI.Chapter18.entry10 q := by
  unfold entry10
  intro hq
  change ‖q‖ < 1 at hq
  have hC : C10 q = (∑' n : ℕ, ((chi3 (n+1):ℂ)*
      (n+1 : ℕ)^2*q^(n+1)/(1-q^(n+1)))) := by
    unfold C10
    apply tsum_congr
    intro n
    push_cast <;> ring
  have hD : D10 q = (∑' n : ℕ, ((n+1 : ℕ)^2*q^(n+1)/
      (1+q^(n+1)+q^(2*(n+1))))) := by
    unfold D10
    apply tsum_congr
    intro n
    push_cast <;> ring
  rw [← hC,← hD]
  by_cases hq0 : q=0
  · subst q
    have ha := Entry_18_2_8.entry_18_2_8 0 (by simp [printedDomain])
    change cubicA 0 = 1+6*S0 0 at ha
    have ha' : cubicA 0 = 1 := by simpa [S0,pow_succ] using ha
    simp [ha',C10,D10,pow_succ]
  · obtain ⟨w,v,hs,hp,hw,hv⟩ := third_roots
    rw [cubic_identity q w v hq hs hp hw hv,
      b_cube q w v hq hq0 hs hp hw hv,← d_cube q hq hq0]

end RNotes.PartI.Chapter18.Entry_18_2_10


