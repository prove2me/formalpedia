-- Prove2me | Definitions.hex_03.hex_da.Def_RNotes_PartI_Chapter14_Entry_14_3_5
-- name    : RNotes_PartI_Chapter14_Entry_14_3_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:04:07.722049+00:00
-- url     : https://prove2.me/theorems/03da6bca-a4da-51bb-a63e-e6c742d3597a
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Entry_14_3_5
-- statement:
--   Support module `RNotes.PartI.Chapter14.Entry_14_3_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 68 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Entry_14_3_5 of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 14.3.5

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.3.5.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_3_5` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_3_5

open RNotes RNotes.PartI.Chapter14


open Filter Set
open scoped Topology BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup
open RNotes.PartII.Chapter01.QPochhammerLogDerivative

noncomputable section

-- The private fixed-base logarithmic derivative lemmas through Kdiff are
-- reproduced from Part I, Entry 18.2.25 at the source pin. The target here
-- requires a further derivative, at a primitive cube root of unity.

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

private lemma orbitZero181 (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (m : ℤ) :
    thetaPair212 Q (Q^m) = 0 := by
  have hh := orbit_predicate_transport212 Q 1 hQ0 one_ne_zero
    (fun w => thetaPair212 Q w = 0) (by
      intro w hw
      change thetaPair212 Q (Q*w) = 0 ↔ thetaPair212 Q w = 0
      rw [thetaPair_shift212 Q w hQ hQ0 hw]
      simp [hw]) m
  simpa only [mul_one] using hh.mpr (thetaPair_one212 Q hQ)

private noncomputable def K (Q z : ℂ) : ℂ :=
  z * deriv (thetaLog212 Q) z

private noncomputable def T (Q z : ℂ) (n : ℕ) : ℂ :=
  ((n+1 : ℕ) : ℂ)*z^(n+1)/(1-Q^(n+1))

private noncomputable def S (Q z : ℂ) : ℂ :=
  ∑' n : ℕ, T Q z n

private lemma S_eq (Q z : ℂ) : S Q z = z * D181 Q z := by
  unfold S D181
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold T
  rw [pow_succ]
  ring

private lemma T_summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (T Q z) := by
  have h : (fun n : ℕ => z*(((n+1 : ℕ) : ℂ)*z^n/(1-Q^(n+1)))) =
      T Q z := by
    funext n
    unfold T
    rw [pow_succ]
    ring
  rw [← h]
  exact (Dsummable181 Q z hQ hz).mul_left z

private lemma inverseDerivative (Q z : ℂ) (hz0 : z ≠ 0) :
    HasDerivAt (fun w : ℂ => Q/w) (-(Q/z^2)) z := by
  convert (hasDerivAt_inv hz0).const_mul Q using 1 <;> (try rfl) <;>
    simp [div_eq_mul_inv, mul_neg]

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

/-- Differentiate the theta addition identity at a cancelling pair. -/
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


private def Vterm (Q x : ℂ) (n : ℕ) : ℂ :=
  ((n+1 : ℕ) : ℂ)^2*x^n/(1-Q^(n+1))

private def V (Q x : ℂ) : ℂ := ∑' n : ℕ, Vterm Q x n

private def Rterm (Q x : ℂ) (n : ℕ) : ℂ :=
  ((n+1 : ℕ) : ℂ)^2*x^(n+1)/(1-Q^(n+1))

private def RR (Q x : ℂ) : ℂ := ∑' n : ℕ, Rterm Q x n

private lemma squareGeom {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^2*r^n) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  have h0 := summable_geometric_of_lt_one hr0 hr
  have h1 : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h2 : Summable (fun n : ℕ => (n:ℝ)^2*r^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hn
  apply ((h2.add (h1.mul_left 2)).add h0).congr
  intro n
  change (n:ℝ)^2*r^n+2*((n:ℝ)*r^n)+r^n = ((n+1:ℕ):ℝ)^2*r^n
  push_cast
  ring

private lemma Vmajor (Q : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^2*r^n/(1-‖Q‖)) :=
  (squareGeom hr0 hr).div_const _

private lemma Vbound (Q x : ℂ) (hQ : ‖Q‖ < 1) {r : ℝ}
    (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖Vterm Q x n‖ ≤ ((n+1:ℕ):ℝ)^2*r^n/(1-‖Q‖) := by
  simp only [Vterm,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((n+1:ℕ):ℝ)^2*‖x‖^n/(1-‖Q‖) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) (denLower181 Q hQ n)
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx _) (by positivity))
      (sub_nonneg.mpr hQ.le)

private lemma V_summable (Q x : ℂ) (hQ : ‖Q‖ < 1) (hx : ‖x‖ < 1) :
    Summable (Vterm Q x) :=
  (Vmajor Q (norm_nonneg x) hx).of_norm_bounded (Vbound Q x hQ le_rfl)

private lemma RR_eq (Q x : ℂ) : RR Q x = x*V Q x := by
  unfold RR V
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold Rterm Vterm
  rw [pow_succ]
  ring

private lemma RR_summable (Q x : ℂ) (hQ : ‖Q‖ < 1) (hx : ‖x‖ < 1) :
    Summable (Rterm Q x) := by
  apply ((V_summable Q x hQ hx).mul_left x).congr
  intro n
  unfold Vterm Rterm
  rw [pow_succ]
  ring

private lemma S_deriv (Q x : ℂ) (hQ : ‖Q‖ < 1) (hx : ‖x‖ < 1) :
    HasDerivAt (S Q) (V Q x) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have hr0 : 0 < r := (norm_nonneg x).trans_lt hxr
  have hm : x ∈ Metric.ball (0:ℂ) r := by
    simpa [Metric.mem_ball,dist_zero_right] using hxr
  unfold S V
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) => T Q w n)
    (g' := fun (n : ℕ) (w : ℂ) => Vterm Q w n)
    (u := fun n : ℕ => ((n+1:ℕ):ℝ)^2*r^n/(1-‖Q‖))
    (t := Metric.ball (0:ℂ) r) (y₀ := (0:ℂ)) (y := x)
    (Vmajor Q hr0.le hr) Metric.isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected ?_ ?_
    (Metric.mem_ball_self hr0) ?_ hm
  · intro n w _
    have hp : HasDerivAt (fun w : ℂ => w^(n+1))
        (((n+1:ℕ):ℂ)*w^n) w := by
      simpa using hasDerivAt_pow (n+1) w
    simpa only [T,Vterm,pow_two,mul_assoc] using
      (hp.const_mul ((n+1:ℕ):ℂ)).div_const (1-Q^(n+1))
  · intro n w hw
    have hw' : ‖w‖ < r := by
      simpa [Metric.mem_ball,dist_zero_right] using hw
    exact Vbound Q w hQ hw'.le n
  · simp [T,pow_succ]

private lemma Lhead (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hx : ‖Q*z‖ < 1) (hy : ‖Q/z‖ < 1) :
    HasDerivAt (thetaLog212 Q)
      (1/(1-z)^2+Q*D181 Q (Q*z)+Q/z^2*D181 Q (Q/z)) z := by
  have hd0 : 1-z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hm : HasDerivAt (fun w : ℂ => Q*w) Q z := by
    first | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id z).const_mul Q | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
  have hi := inverseDerivative Q z hz0
  have hf : HasDerivAt (fun w : ℂ => w/(1-w)) (1/(1-z)^2) z := by
    have hh := (hasDerivAt_id z).div
      ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)) hd0
    convert hh using 1 <;> (try rfl) <;> simp [id] <;> field_simp [hd0] <;> ring
  have h := (hf.add ((Hderiv181 Q (Q*z) hQ hx).comp z hm)).sub
    ((Hderiv181 Q (Q/z) hQ hy).comp z hi)
  have he : thetaLog212 Q =ᶠ[𝓝 z]
      (fun w => w/(1-w)+H181 Q (Q*w)-H181 Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id hz0,evNe181 continuousAt_id hz1,
      evNorm181 hm.continuousAt hx,evNorm181 hi.continuousAt hy] with w hw0 hw1 hw2 hw3
    exact thetaLogHead181 Q w hQ hQ0 hw0 hw1 hw2 hw3
  convert h.congr_of_eventuallyEq he using 1 <;> (try rfl) <;> ring

private lemma Khead (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hx : ‖Q*z‖ < 1) (hy : ‖Q/z‖ < 1) :
    K Q z = z/(1-z)^2+S Q (Q*z)+S Q (Q/z) := by
  rw [K,(Lhead Q z hQ hQ0 hz0 hz1 hx hy).deriv]
  simp only [S_eq]
  field_simp [hz0,sub_ne_zero.mpr hz1.symm] <;> ring

private lemma rational_deriv (z : ℂ) (hz1 : z ≠ 1) :
    HasDerivAt (fun w : ℂ => w/(1-w)^2) ((1+z)/(1-z)^3) z := by
  have hd0 : 1-z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have h := (hasDerivAt_id z).div
    (((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)).pow 2)
    (pow_ne_zero 2 hd0)
  convert h using 1 <;> (try rfl) <;> simp [id] <;> field_simp [hd0] <;> ring

private lemma Khead_deriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hx : ‖Q*z‖ < 1) (hy : ‖Q/z‖ < 1) :
    HasDerivAt (K Q)
      ((z*(1+z)/(1-z)^3+RR Q (Q*z)-RR Q (Q/z))/z) z := by
  have hm : HasDerivAt (fun w : ℂ => Q*w) Q z := by
    first | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id z).const_mul Q | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
  have hi := inverseDerivative Q z hz0
  have h := ((rational_deriv z hz1).add ((S_deriv Q (Q*z) hQ hx).comp z hm)).add
    ((S_deriv Q (Q/z) hQ hy).comp z hi)
  have he : K Q =ᶠ[𝓝 z]
      (fun w => w/(1-w)^2+S Q (Q*w)+S Q (Q/w)) := by
    filter_upwards [evNe181 continuousAt_id hz0,evNe181 continuousAt_id hz1,
      evNorm181 hm.continuousAt hx,evNorm181 hi.continuousAt hy] with w hw0 hw1 hw2 hw3
    exact Khead Q w hQ hQ0 hw0 hw1 hw2 hw3
  apply (h.congr_of_eventuallyEq he).congr_deriv
  change (1+z)/(1-z)^3+V Q (Q*z)*Q+V Q (Q/z)*(-(Q/z^2)) = _
  simp only [RR_eq]
  field_simp [hz0,sub_ne_zero.mpr hz1.symm] <;> ring

-- A further differentiation of Kdiff, in its second argument, at a
-- cancelling pair. No formula for the cubic character is assumed.
set_option maxHeartbeats 2000000 in
private lemma K_cubic_deriv (Q a : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hai : a⁻¹ = a^2)
    (hx : ‖Q*a‖ < 1) (hy : ‖Q/a‖ < 1)
    (ha : thetaPair212 Q a ≠ 0) :
    HasDerivAt (K Q)
      (-(qPochhammerInf Q Q)^6/(a*(thetaPair212 Q a)^3)) a := by
  let B := thetaPair212 Q
  let E := qPochhammerInf Q Q
  have hbi : B a⁻¹ ≠ 0 := by
    rw [show B a⁻¹ = -B a/a from pairInv Q a hQ hQ0 ha0]
    exact div_ne_zero (neg_ne_zero.mpr ha) ha0
  have hia : a⁻¹*a = 1 := inv_mul_cancel₀ ha0
  have hbia : B (a*a) = B a⁻¹ := by rw [← pow_two,← hai]
  have hba2 : B (a*a) ≠ 0 := by rw [hbia]; exact hbi
  have hb (w : ℂ) (hw : w ≠ 0) : DifferentiableAt ℂ B w :=
    thetaPair_differentiableAt212 Q w hQ hw
  have hla := (Lhead Q a hQ hQ0 ha0 ha1 hx hy).differentiableAt
  have hd1 : HasDerivAt (fun w : ℂ => a⁻¹*w) a⁻¹ a := by
    first | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul a⁻¹; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id a).const_mul a⁻¹ | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹) | simpa only [mul_one] using (hasDerivAt_id a).const_mul a⁻¹
  have hd2 : HasDerivAt (fun w : ℂ => a*w) a a := by
    first | (have hsimpa_aux := (hasDerivAt_id a).const_mul a; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul a; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id a).const_mul a | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul a) | simpa only [mul_one] using (hasDerivAt_id a).const_mul a
  have hqmul : HasDerivAt (fun w : ℂ => Q*w) Q a := by
    first | (have hsimpa_aux := (hasDerivAt_id a).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id a).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | exact (hasDerivAt_id a).const_mul Q | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id a).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id a).const_mul Q
  have hqdiv := inverseDerivative Q a ha0
  have hb1 : HasDerivAt B (-E^2) (a⁻¹*a) := by
    rw [hia]
    have hh := (hb 1 one_ne_zero).hasDerivAt
    change HasDerivAt B (deriv (thetaPair212 Q) 1) 1 at hh
    rw [thetaPair_deriv_one212 Q hQ] at hh
    exact hh
  have hdp := hb1.comp a hd1
  have hcomp := (hb (a*a) (mul_ne_zero ha0 ha0)).comp a hd2.differentiableAt
  let g : ℂ → ℂ := fun w => E^4*B (a*w)/(B a⁻¹*B a*(B w)^2)
  have hg : DifferentiableAt ℂ g a := by
    dsimp only [g]
    exact (hcomp.const_mul (E^4)).div
      (((hb a ha0).pow 2).const_mul (B a⁻¹*B a))
      (mul_ne_zero (mul_ne_zero hbi ha) (pow_ne_zero 2 ha))
  have hR := (hasDerivAt_const a (K Q a)).add (hdp.mul hg.hasDerivAt)
  have hR' : HasDerivAt (fun w : ℂ => K Q a+B (a⁻¹*w)*g w)
      (-E^2*a⁻¹*g a) a := by
    change HasDerivAt (fun w : ℂ => K Q a+B (a⁻¹*w)*g w)
      (0+((-E^2*a⁻¹)*g a+B (a⁻¹*a)*deriv g a)) a at hR
    rw [hia,show B 1=0 from thetaPair_one212 Q hQ,zero_mul,add_zero,zero_add] at hR
    exact hR
  have he : K Q =ᶠ[𝓝 a] (fun w => K Q a+B (a⁻¹*w)*g w) := by
    filter_upwards [evNe181 continuousAt_id ha0,evNe181 continuousAt_id ha1,
      evNe181 (hb a ha0).continuousAt ha,evNe181 hcomp.continuousAt hba2,
      evNorm181 hqmul.continuousAt hx,evNorm181 hqdiv.continuousAt hy] with w hw0 hw1 hbw habw hmw hdw
    have hh := Kdiff Q a w hQ hQ0 ha0 hw0 ha hbw habw hla
      (Lhead Q w hQ hQ0 hw0 hw1 hmw hdw).differentiableAt
    change K Q a-K Q w =
      -E^4*B (a⁻¹*w)*B (a*w)/(B a⁻¹*B a*(B w)^2) at hh
    change K Q w = K Q a+B (a⁻¹*w)*g w
    calc
      _ = K Q a-(K Q a-K Q w) := by ring
      _ = _ := by rw [hh]; dsimp only [g]; ring
  apply (hR'.congr_of_eventuallyEq he).congr_deriv
  change -E^2*a⁻¹*g a = -E^6/(a*(B a)^3)
  dsimp only [g]
  rw [hbia]
  field_simp [ha0,ha,hbi] <;> ring

private def E (z : ℂ) : ℂ := qPochhammerInfinity z z

private def c (n : ℕ) : ℂ := ((chi3 (n+1) : ℤ) : ℂ)

private def M (Q : ℂ) : ℂ := ∑' n : ℕ, c n*Rterm Q Q n

-- The primitive-root facts are as in Part I, Entry 14.3.7.
private theorem root_primitive : IsPrimitiveRoot RNotes.PartI.Chapter14.omega 3 := by
  unfold RNotes.PartI.Chapter14.omega
  simpa using Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem root_norm : ‖RNotes.PartI.Chapter14.omega‖ = 1 :=
  root_primitive.norm'_eq_one (by decide)

private theorem root_sum : 1 + RNotes.PartI.Chapter14.omega +
    RNotes.PartI.Chapter14.omega^2 = 0 := by
  have h3 := root_primitive.pow_eq_one
  have hne : RNotes.PartI.Chapter14.omega ≠ 1 := by
    intro he
    have h := root_primitive.dvd_of_pow_eq_one 1 (by simpa [he])
    norm_num at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero]
  linear_combination h3


private lemma char_power (a : ℂ) (ha3 : a^3=1) (hai : a⁻¹=a^2) (m : ℕ) :
    a^m-(a⁻¹)^m = (a-a^2)*((chi3 m : ℤ):ℂ) := by
  have hred (b : ℂ) (hb : b^3=1) : b^m=b^(m%3) := by
    calc
      _ = b^(m%3+3*(m/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hb,one_pow,mul_one]
  have hb3 : (a⁻¹)^3=1 := by rw [inv_pow,ha3,inv_one]
  have ha4 : (a^2)^2=a := by
    calc
      _ = a*a^3 := by ring
      _ = _ := by rw [ha3,mul_one]
  rw [hred a ha3,hred a⁻¹ hb3]
  have hm := Nat.mod_lt m (by decide : 0<3)
  interval_cases h : m%3 <;> simp [chi3,h,hai,ha4] <;> ring

private lemma RR_character (Q a : ℂ) (hQ : ‖Q‖ < 1)
    (ha3 : a^3=1) (hai : a⁻¹=a^2)
    (hx : ‖Q*a‖ < 1) (hy : ‖Q/a‖ < 1) :
    RR Q (Q*a)-RR Q (Q/a) = (a-a^2)*M Q := by
  unfold RR M
  rw [← (RR_summable Q (Q*a) hQ hx).tsum_sub (RR_summable Q (Q/a) hQ hy),
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hh := char_power a ha3 hai (n+1)
  unfold Rterm c
  simp only [div_eq_mul_inv,mul_pow]
  calc
    _ = (((n+1:ℕ):ℂ)^2*Q^(n+1))*(a^(n+1)-(a⁻¹)^(n+1))*
        (1-Q^(n+1))⁻¹ := by ring
    _ = _ := by rw [hh]; ring

-- The triple factor identity and the product head, at a cubic root.
private lemma cubic_pair (Q a : ℂ) (hQ : ‖Q‖ < 1)
    (ha3 : a^3=1) (hs : a^2+a+1=0) (hai : a⁻¹=a^2) :
    thetaPair212 Q a*E Q=(1-a)*E (Q^3) := by
  have h := RNotes.PartI.Chapter03.RRDegreeThreeTheta.qp_cube Q Q a hQ ha3 hs
  change E Q*qPochhammerInfinity (a*Q) Q*qPochhammerInfinity (a^2*Q) Q =
    E (Q^3) at h
  rw [thetaPair_head212 Q a hQ]
  change ((1-a)*(qPochhammerInfinity (Q*a) Q*qPochhammerInfinity (Q/a) Q))*E Q = _
  rw [show Q/a=a^2*Q by rw [div_eq_mul_inv,hai]; ring,
    show Q*a=a*Q by ring]
  calc
    _ = (1-a)*(E Q*qPochhammerInfinity (a*Q) Q*qPochhammerInfinity (a^2*Q) Q) := by ring
    _ = _ := by rw [h]

-- b(q)^3 = E(q)^9/E(q^3)^3, in its character-weighted Lambert form.
set_option maxHeartbeats 2000000 in
private theorem character_lambert (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    1-9*M Q = E Q^9/E (Q^3)^3 := by
  let a := RNotes.PartI.Chapter14.omega
  have ha3 : a^3=1 := root_primitive.pow_eq_one
  have hs : 1+a+a^2=0 := root_sum
  have hs' : a^2+a+1=0 := by linear_combination hs
  have han : ‖a‖=1 := root_norm
  have ha0 : a ≠ 0 := by intro h; simp [h] at han
  have ha1 : a ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hai : a⁻¹=a^2 := by
    rw [← one_div]
    apply (div_eq_iff ha0).2
    calc
      (1:ℂ) = a^3 := ha3.symm
      _ = a^2*a := by ring
  have hx : ‖Q*a‖ < 1 := by rw [norm_mul,han,mul_one]; exact hQ
  have hy : ‖Q/a‖ < 1 := by rw [norm_div,han,div_one]; exact hQ
  have he : E Q ≠ 0 := poch_ne181 Q Q hQ hQ
  have hQ3 : ‖Q^3‖ < 1 := normPow_lt181 hQ 2
  have he3 : E (Q^3) ≠ 0 := poch_ne181 _ _ hQ3 hQ3
  have h1 : 1-a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hp := cubic_pair Q a hQ ha3 hs' hai
  have hb : thetaPair212 Q a ≠ 0 := by
    intro h
    rw [h,zero_mul] at hp
    exact (mul_ne_zero h1 he3) hp.symm
  have hPval : thetaPair212 Q a=(1-a)*E (Q^3)/E Q := (eq_div_iff he).2 hp
  have hD := (Khead_deriv Q a hQ hQ0 ha0 ha1 hx hy).deriv.symm.trans
    (K_cubic_deriv Q a hQ hQ0 ha0 ha1 hai hx hy hb).deriv
  change (a*(1+a)/(1-a)^3+RR Q (Q*a)-RR Q (Q/a))/a =
    -E Q^6/(a*(thetaPair212 Q a)^3) at hD
  have hscaled : a*(1+a)/(1-a)^3+RR Q (Q*a)-RR Q (Q/a) =
      -E Q^6/(thetaPair212 Q a)^3 := by
    calc
      _ = a*((a*(1+a)/(1-a)^3+RR Q (Q*a)-RR Q (Q/a))/a) := by
        field_simp [ha0] <;> ring
      _ = _ := by rw [hD]; field_simp [ha0,hb] <;> ring
  rw [add_sub_assoc, RR_character Q a hQ ha3 hai hx hy,
    show a*(1+a) = -1 by linear_combination hs] at hscaled
  have ha4 : a^4=a := by
    rw [show a^4=a*a^3 by ring,ha3,mul_one]
  have hsq : (a-a^2)^2 = -3 := by
    linear_combination hs - 2*ha3 + ha4
  have hcub : (1-a)^3 = -3*(a-a^2) := by linear_combination -ha3
  have h9 : (1-a)^3*(a-a^2)=9 := by
    rw [hcub,show -3*(a-a^2)*(a-a^2) = -3*(a-a^2)^2 by ring,hsq]
    norm_num
  calc
    _ = 1-((1-a)^3*(a-a^2))*M Q := by rw [h9]
    _ = -(1-a)^3*(-1/(1-a)^3+(a-a^2)*M Q) := by field_simp [h1] <;> ring
    _ = -(1-a)^3*(-E Q^6/(thetaPair212 Q a)^3) := by rw [hscaled]
    _ = _ := by rw [hPval]; field_simp [h1,he,he3] <;> ring

-- The product is represented by an absolutely summable series of logs.
-- This gives a single complex antiderivative, not a real-only function.
private def wt (n : ℕ) : ℤ := (n+1 : ℤ)*chi3 (n+1)

private def logTerm (n : ℕ) (z : ℂ) : ℂ :=
  (wt n : ℂ)*Complex.log (1-z^(n+1))

private def dlogTerm (n : ℕ) (z : ℂ) : ℂ :=
  -(c n*((n+1:ℕ):ℂ)^2*z^n)/(1-z^(n+1))

private def W (z : ℂ) : ℂ := ∑' n : ℕ, logTerm n z

private def F (z : ℂ) : ℂ := Complex.log z+9*W z

private lemma c_norm (n : ℕ) : ‖c n‖ ≤ 1 := by
  unfold c chi3
  split_ifs <;> norm_num

private lemma factor_slit (z : ℂ) (hz : ‖z‖ < 1) (n : ℕ) :
    (1-z^(n+1)) ∈ Complex.slitPlane := by
  apply Or.inl
  rw [Complex.sub_re,Complex.one_re]
  have h := normPow_lt181 hz n
  linarith [Complex.re_le_norm (z^(n+1))]

private lemma logTerm_deriv (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (logTerm n) (dlogTerm n z) z := by
  have hp : HasDerivAt (fun w : ℂ => w^(n+1)) (((n+1:ℕ):ℂ)*z^n) z := by
    simpa using hasDerivAt_pow (n+1) z
  have h := (((hasDerivAt_const z (1:ℂ)).sub hp).clog (factor_slit z hz n)).const_mul
    (wt n : ℂ)
  change HasDerivAt (logTerm n)
    ((wt n:ℂ)*((0-((n+1:ℕ):ℂ)*z^n)/(1-z^(n+1)))) z at h
  apply h.congr_deriv
  simp only [wt,c,dlogTerm,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,
    Nat.cast_add,Nat.cast_one,zero_sub]
  ring

private lemma dlog_bound {r : ℝ} (hr : r < 1) (z : ℂ) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖dlogTerm n z‖ ≤ ((n+1:ℕ):ℝ)^2*r^n/(1-r) := by
  have hden : 1-r ≤ ‖1-z^(n+1)‖ :=
    (sub_le_sub_left hz 1).trans (denLower181 z (hz.trans_lt hr) n)
  simp only [dlogTerm,norm_div,norm_neg,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ ((n+1:ℕ):ℝ)^2*‖z‖^n/(1-r) := by
      apply (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hr) hden).trans
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
      calc
        ‖c n‖*((n+1:ℕ):ℝ)^2*‖z‖^n ≤ 1*((n+1:ℕ):ℝ)^2*‖z‖^n := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (c_norm n) (by positivity)) (by positivity)
        _ = _ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity))
      (sub_nonneg.mpr hr.le)

private lemma log_data (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => logTerm n z) ∧
    HasDerivAt W (∑' n : ℕ, dlogTerm n z) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hm : z ∈ Metric.ball (0:ℂ) r := by
    simpa [Metric.mem_ball,dist_zero_right] using hzr
  have h0 : (0:ℂ) ∈ Metric.ball (0:ℂ) r := Metric.mem_ball_self hr0
  have hs : Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^2*r^n/(1-r)) :=
    (squareGeom hr0.le hr).div_const _
  have hf (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) r) :
      HasDerivAt (logTerm n) (dlogTerm n w) w := by
    have hn : ‖w‖ < r := by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact logTerm_deriv n w (hn.trans hr)
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) r) :
      ‖dlogTerm n w‖ ≤ ((n+1:ℕ):ℝ)^2*r^n/(1-r) := by
    have hn : ‖w‖ < r := by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact dlog_bound hr w hn.le n
  have hsum0 : Summable (fun n : ℕ => logTerm n 0) := by
    simp [logTerm,pow_succ]
  constructor
  · exact summable_of_summable_hasDerivAt_of_isPreconnected hs Metric.isOpen_ball
      (convex_ball (0:ℂ) r).isPreconnected hf hb h0 hsum0 hm
  · exact hasDerivAt_tsum_of_isPreconnected hs Metric.isOpen_ball
      (convex_ball (0:ℂ) r).isPreconnected hf hb h0 hsum0 hm

private lemma exp_W (z : ℂ) (hz : ‖z‖ < 1) :
    Complex.exp (W z) = weightedProduct z := by
  have h := (log_data z hz).1.hasSum.cexp
  have he : (fun n : ℕ => Complex.exp (logTerm n z)) =
      (fun n : ℕ => (1-z^(n+1))^((n+1:ℤ)*chi3 (n+1))) := by
    funext n
    unfold logTerm wt
    rw [Complex.exp_int_mul,Complex.exp_log (Complex.slitPlane_ne_zero (factor_slit z hz n))]
  change HasProd (fun n : ℕ => Complex.exp (logTerm n z)) (Complex.exp (W z)) at h
  rw [he] at h
  exact h.tprod_eq.symm

private lemma W_scaled (z : ℂ) :
    z*(∑' n : ℕ, dlogTerm n z) = -M z := by
  unfold M
  rw [← tsum_mul_left,← tsum_neg]
  apply tsum_congr
  intro n
  unfold dlogTerm Rterm
  rw [pow_succ]
  ring

private lemma F_deriv (q : ℝ) (hq0 : 0 < q) (hq : q < 1) :
    HasDerivAt F (fMinus (q:ℂ)^9/((q:ℂ)*fMinus ((q:ℂ)^3)^3)) (q:ℂ) := by
  let z : ℂ := q
  have hz0 : z ≠ 0 := by dsimp only [z]; exact_mod_cast hq0.ne'
  have hz : ‖z‖ < 1 := by simpa [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0] using hq
  have hslit : z ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hq0
  have h := (Complex.hasDerivAt_log hslit).add ((log_data z hz).2.const_mul (9:ℂ))
  change HasDerivAt F (z⁻¹+9*(∑' n : ℕ, dlogTerm n z)) z at h
  change HasDerivAt F (E z^9/(z*E (z^3)^3)) z
  apply h.congr_deriv
  have hW : (∑' n : ℕ, dlogTerm n z) = -M z/z :=
    (eq_div_iff hz0).2 (by simpa only [mul_comm] using W_scaled z)
  calc
    _ = (1-9*M z)/z := by rw [hW]; field_simp [hz0] <;> ring
    _ = _ := by rw [character_lambert z hz hz0]; ring

private lemma F_exp (q : ℝ) (hq0 : 0 < q) (hq : q < 1) :
    (Real.rpow q (1/9):ℂ)*weightedProduct (q:ℂ) = Complex.exp (F (q:ℂ)/9) := by
  have hz : ‖(q:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0] using hq
  have hp : Complex.exp (Complex.log (q:ℂ)/9) = (Real.rpow q (1/9):ℂ) := by
    have hr : Real.rpow q (1/9) = Real.exp (Real.log q * (1/9)) :=
      Real.rpow_def_of_pos hq0 (1/9)
    rw [hr,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_log hq0.le] <;>
      congr 1 <;> push_cast <;> ring
  unfold F
  rw [show (Complex.log (q:ℂ)+9*W (q:ℂ))/9 = Complex.log (q:ℂ)/9+W (q:ℂ) by ring,
    Complex.exp_add,hp,exp_W (q:ℂ) hz]


/-- Entry 14.3.5: `entry_14_3_5` holds for all parameters. -/
theorem entry_14_3_5  : RNotes.PartI.Chapter14.entry_14_3_5  := by
  unfold RNotes.PartI.Chapter14.entry_14_3_5
  refine ⟨F, ?_, ?_⟩
  · intro q hq
    rcases hq with ⟨hq0,hq1⟩
    exact F_deriv q hq0 hq1
  · intro q hq
    rcases hq with ⟨hq0,hq1⟩
    exact F_exp q hq0 hq1

end

end RNotes.PartI.Chapter14.Entry_14_3_5


