-- Prove2me | Definitions.hex_96.hex_ee.Def_RNotes_PartI_Chapter14_Entry_14_3_1
-- name    : RNotes_PartI_Chapter14_Entry_14_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:02:40.412068+00:00
-- url     : https://prove2.me/theorems/96eedcd2-e432-56d7-b551-6a65c55f0aca
-- title:
--   Lost Notebook formalization support module PartI.Chapter14.Entry_14_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter14.Entry_14_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 58 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter14.Entry_14_3_1 of the rnote repository at 10f18208.

import Definitions.hex_cb.hex_58.Def_RNotes_PartI_Chapter14_Statements
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true


/-!
# Part I, Entry 14.3.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 14.3.1.
The statement is the proposition `RNotes.PartI.Chapter14.entry_14_3_1` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter14.Entry_14_3_1

open RNotes RNotes.PartI.Chapter14

open Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup
open RNotes.PartII.Chapter01.QPochhammerLogDerivative

noncomputable section

/- The following private theta-logarithmic-derivative machinery is adapted
   from Part I, Entry 18.2.25, at the pinned commit. -/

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

private lemma orbitZero181 (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (m : ℤ) :
    thetaPair212 Q (Q^m) = 0 := by
  have hh := orbit_predicate_transport212 Q 1 hQ0 one_ne_zero
    (fun w => thetaPair212 Q w = 0) (by
      intro w hw
      change thetaPair212 Q (Q*w) = 0 ↔ thetaPair212 Q w = 0
      rw [thetaPair_shift212 Q w hQ hQ0 hw]
      simp [hw]) m
  simpa only [mul_one] using hh.mpr (thetaPair_one212 Q hQ)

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
    K Q z = S Q z + S Q (Q/z) := by
  rw [K, (Ldisk Q z hQ hQ0 hz0 hz hz').deriv, S_eq, S_eq]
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

private def split3Equiv : Fin 3 × ℕ ≃ ℕ where
  toFun p := 3*p.2+p.1.val
  invFun n := (⟨n%3,Nat.mod_lt _ (by decide)⟩,n/3)
  left_inv p := by
    rcases p with ⟨i,n⟩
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

private theorem qp_split3_25 (z Q : ℂ) (hQ : ‖Q‖ < 1) :
    qPochhammerInfinity z Q = qPochhammerInfinity z (Q^3)*qPochhammerInfinity (z*Q) (Q^3)*qPochhammerInfinity (z*Q^2) (Q^3) := by
  let f := qPochhammerFactor z Q
  have hm : Multipliable (fun p : Fin 3 × ℕ => f (split3Equiv p)) :=
    (split3Equiv.multipliable_iff (f := f)).mpr (qPochhammer_converges z Q hQ).multipliable
  have hrow (i : Fin 3) :
      (fun n : ℕ => f (split3Equiv (i,n))) =
        qPochhammerFactor (z*Q^i.val) (Q^3) := by
    funext n
    simp only [f,split3Equiv,Equiv.coe_fn_mk,qPochhammerFactor,
      pow_add,pow_mul]
    ring
  have hQ3 : ‖Q^3‖ < 1 := normPow_lt181 hQ 2
  have hrows (i : Fin 3) : Multipliable (fun n : ℕ => f (split3Equiv (i,n))) := by
    rw [hrow]
    exact (qPochhammer_converges _ _ hQ3).multipliable
  calc
    qPochhammerInfinity z Q = ∏' p : Fin 3 × ℕ, f (split3Equiv p) :=
      (split3Equiv.tprod_eq f).symm
    _ = ∏' i : Fin 3, ∏' n : ℕ, f (split3Equiv (i,n)) :=
      hm.tprod_prod' hrows
    _ = ∏' i : Fin 3, qPochhammerInfinity (z*Q^i.val) (Q^3) := by
      apply tprod_congr
      intro i
      rw [hrow]
      rfl
    _ = _ := by rw [tprod_fintype,Fin.prod_univ_three]; simp

private noncomputable def F (p : ℂ) : ℂ := qPochhammerInf p p

private lemma phi_euler (p : ℂ) (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    phi (-p) = F p^2/F (p^2) := by
  have hp2 : ‖p^2‖ < 1 := normPow_lt181 hp 1
  have hF2 : F (p^2) ≠ 0 := poch_ne181 _ _ hp2 hp2
  have hphi := phiProduct181 (-p) (neg_ne_zero.mpr hp0) (by simpa using hp)
  simp only [neg_sq, neg_neg] at hphi
  have hdiv : p^2/p=p := by field_simp [hp0]
  have hB : thetaPair212 (p^2) p = (qPochhammerInf p (p^2))^2 := by
    unfold thetaPair212
    rw [hdiv]
    ring
  have hsplit : F p = qPochhammerInf p (p^2)*F (p^2) := by
    first | (have hsimpa_aux := qPochhammerInfinity_even_odd p p hp; simp only [F, pow_two] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := qPochhammerInfinity_even_odd p p hp; simp only [F, pow_two] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact qPochhammerInfinity_even_odd p p hp
          | (delta F; simpa only [F, pow_two] using qPochhammerInfinity_even_odd p p hp)
          | (delta pow_two; simpa only [F, pow_two] using qPochhammerInfinity_even_odd p p hp)
          | simpa only [F, pow_two] using qPochhammerInfinity_even_odd p p hp
  rw [hphi,hB,hsplit]
  change F (p^2)*(qPochhammerInf p (p^2))^2 =
    (qPochhammerInf p (p^2)*F (p^2))^2/F (p^2)
  field_simp [hF2] <;> ring


private lemma psi_euler (p : ℂ) (hp : ‖p‖ < 1) :
    psi p = F (p^2)^2/F p := by
  have hF : F p ≠ 0 := poch_ne181 p p hp hp
  have hmul : F p*qPochhammerInfinity (-p) p=F (p^2) :=
    qPochhammerInfinity_mul_neg p p hp
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi p = _
  rw [RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct p hp]
  change F (p^2)*qPochhammerInfinity (-p) p=F (p^2)^2/F p
  rw [← hmul]
  field_simp [hF] <;> ring

private lemma pair_at (p : ℂ) (hp0 : p ≠ 0) (k j : ℕ) (h : k+j=6) :
    thetaPair212 (p^6) (p^k) =
      qPochhammerInfinity (p^k) (p^6)*qPochhammerInfinity (p^j) (p^6) := by
  have he : p^6/p^k=p^j := by
    apply (div_eq_iff (pow_ne_zero k hp0)).2
    rw [← pow_add, Nat.add_comm j k,h]
  unfold thetaPair212
  rw [he]
  rfl

private lemma split_six (p : ℂ) (hp : ‖p‖ < 1) :
    S (p^2) p = S (p^6) p + S (p^6) (p^3) + S (p^6) (p^5) := by
  have h2 := normPow_lt181 hp 1
  have h3 := normPow_lt181 hp 2
  have h5 := normPow_lt181 hp 4
  have h6 := normPow_lt181 hp 5
  have hA := T_summable (p^6) p h6 hp
  have hB := T_summable (p^6) (p^3) h6 h3
  have hC := T_summable (p^6) (p^5) h6 h5
  have hadd :
      (∑' n : ℕ, (T (p^6) p n + T (p^6) (p^3) n + T (p^6) (p^5) n)) =
        (∑' n : ℕ, T (p^6) p n) + (∑' n : ℕ, T (p^6) (p^3) n) +
          (∑' n : ℕ, T (p^6) (p^5) n) := by
    exact ((hA.add hB).tsum_add hC).trans
      (congrArg (fun x : ℂ => x + (∑' n : ℕ, T (p^6) (p^5) n)) (hA.tsum_add hB))
  unfold S
  rw [← hadd]
  apply tsum_congr
  intro n
  change T (p^2) p n = T (p^6) p n + T (p^6) (p^3) n + T (p^6) (p^5) n
  have hpw (k : ℕ) : (p^k)^(n+1) = (p^(n+1))^k := by
    rw [← pow_mul, Nat.mul_comm k (n+1),pow_mul]
  have hn2 := den_ne181 (p^2) h2 n
  have hn6 := den_ne181 (p^6) h6 n
  rw [hpw 2] at hn2
  rw [hpw 6] at hn6
  unfold T
  rw [hpw 2,hpw 3,hpw 5,hpw 6]
  generalize p^(n+1) = x at hn2 hn6 ⊢
  field_simp [hn2,hn6] <;> ring

set_option maxHeartbeats 2000000 in
private lemma mixed_lambert (p : ℂ) (hp : ‖p‖ < 1) (hp0 : p ≠ 0) :
    S (p^2) p - 3*S (p^6) (p^3) = p*psi p^2*psi (p^3)^2 := by
  let Q := p^6
  let B := thetaPair212 Q
  let P := fun k : ℕ => qPochhammerInfinity (p^k) Q
  let E := F Q
  have h2 := normPow_lt181 hp 1
  have h3 := normPow_lt181 hp 2
  have h4 := normPow_lt181 hp 3
  have h5 := normPow_lt181 hp 4
  have h6 : ‖Q‖ < 1 := normPow_lt181 hp 5
  have hQ0 : Q ≠ 0 := pow_ne_zero 6 hp0
  have hE0 : E ≠ 0 := poch_ne181 Q Q h6 h6
  have hP0 (k : ℕ) (hk : k ≠ 0) : P k ≠ 0 := by
    apply poch_ne181 Q (p^k) h6
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg p) hp hk
  have hB1 : B p=P 1*P 5 := by
    dsimp only [B,P,Q]
    simpa only [pow_one] using pair_at p hp0 1 5 (by decide)
  have hB2 : B (p^2)=P 2*P 4 := pair_at p hp0 2 4 (by decide)
  have hB3 : B (p^3)=P 3*P 3 := pair_at p hp0 3 3 (by decide)
  have hB4 : B (p^4)=P 4*P 2 := pair_at p hp0 4 2 (by decide)
  have hB10 : B p ≠ 0 := by rw [hB1]; exact mul_ne_zero (hP0 1 (by decide)) (hP0 5 (by decide))
  have hB30 : B (p^3) ≠ 0 := by rw [hB3]; exact mul_ne_zero (hP0 3 (by decide)) (hP0 3 (by decide))
  have hB40 : B (p^4) ≠ 0 := by rw [hB4]; exact mul_ne_zero (hP0 4 (by decide)) (hP0 2 (by decide))
  have hdiv1 : Q/p=p^5 := by dsimp only [Q]; field_simp [hp0] <;> ring
  have hdiv3 : Q/p^3=p^3 := by dsimp only [Q]; field_simp [hp0] <;> ring
  have hp3 : p^3 ≠ 0 := pow_ne_zero 3 hp0
  have hL1 := Ldisk Q p h6 hQ0 hp0 hp (by rw [hdiv1]; exact h5)
  have hL3 := Ldisk Q (p^3) h6 hQ0 hp3 h3 (by rw [hdiv3]; exact h3)
  have hK := Kdiff Q p (p^3) h6 hQ0 hp0 hp3 hB10 hB30
    (by rw [show p*p^3=p^4 by ring]; exact hB40)
    hL1.differentiableAt hL3.differentiableAt
  change K Q p-K Q (p^3) =
    -E^4*B (p⁻¹*p^3)*B (p*p^3)/(B p⁻¹*B p*(B (p^3))^2) at hK
  have hi : p⁻¹*p^3=p^2 := by field_simp [hp0] <;> ring
  rw [hi,show p*p^3=p^4 by ring,
    show B p⁻¹ = -B p/p from pairInv Q p h6 hQ0 hp0] at hK
  have hF2 : F (p^2)=P 2*P 4*E := by
    have h := qp_split3_25 (p^2) (p^2) h2
    rw [show (p^2)^3=Q by dsimp only [Q]; ring,
      show p^2*p^2=p^4 by ring, show p^2*(p^2)^2=Q by dsimp only [Q]; ring] at h
    exact h
  have hF3 : F (p^3)=P 3*E := by
    have h := qPochhammerInfinity_even_odd (p^3) (p^3) h3
    rw [show (p^3)^2=Q by dsimp only [Q]; ring,
      show p^3*p^3=Q by dsimp only [Q]; ring] at h
    exact h
  have hF1 : F p=P 1*P 5*(P 2*P 4)*P 3*E := by
    have hsplit : F p=qPochhammerInfinity p (p^2)*F (p^2) := by
      first | (have hsimpa_aux := qPochhammerInfinity_even_odd p p hp; simp only [F, pow_two] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := qPochhammerInfinity_even_odd p p hp; simp only [F, pow_two] at hsimpa_aux ⊢; exact hsimpa_aux)
            | exact qPochhammerInfinity_even_odd p p hp
            | (delta F; simpa only [F, pow_two] using qPochhammerInfinity_even_odd p p hp)
            | (delta pow_two; simpa only [F, pow_two] using qPochhammerInfinity_even_odd p p hp)
            | simpa only [F, pow_two] using qPochhammerInfinity_even_odd p p hp
    have hodd := qp_split3_25 p (p^2) h2
    rw [show (p^2)^3=Q by dsimp only [Q]; ring,
      show p*p^2=p^3 by ring, show p*(p^2)^2=p^5 by ring] at hodd
    have hodd' : qPochhammerInfinity p (p^2)=P 1*P 3*P 5 := by
      simpa only [P,Q,pow_one] using hodd
    rw [hsplit,hodd',hF2]
    ring
  have hpsi : psi p*psi (p^3)=E^2*B (p^2)/(B p*B (p^3)) := by
    rw [psi_euler p hp,psi_euler (p^3) h3,
      show (p^3)^2=Q by dsimp only [Q]; ring,hF1,hF2,hF3,hB1,hB2,hB3]
    change (P 2*P 4*E)^2/(P 1*P 5*(P 2*P 4)*P 3*E) *
      (E^2/(P 3*E)) = E^2*(P 2*P 4)/(P 1*P 5*(P 3*P 3))
    have halg (u v w x y e : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
        (hw : w ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (he : e ≠ 0) :
        (v*x*e)^2/(u*y*(v*x)*w*e) * (e^2/(w*e)) =
          e^2*(v*x)/(u*y*(w*w)) := by
      field_simp [hu,hv,hw,hx,hy,he] <;> ring
    exact halg (P 1) (P 2) (P 3) (P 4) (P 5) E
      (hP0 1 (by decide)) (hP0 2 (by decide)) (hP0 3 (by decide))
      (hP0 4 (by decide)) (hP0 5 (by decide)) hE0
  have hKprod : K Q p-K Q (p^3)=p*(psi p*psi (p^3))^2 := by
    rw [hK,hpsi,hB1,hB2,hB3,hB4]
    have halg (u v w x y e r : ℂ) (hu : u ≠ 0) (hw : w ≠ 0)
        (hy : y ≠ 0) (hr : r ≠ 0) :
        -e^4*(v*x)*(x*v)/((-(u*y)/r)*(u*y)*(w*w)^2) =
          r*(e^2*(v*x)/(u*y*(w*w)))^2 := by
      field_simp [hu,hw,hy,hr] <;> ring
    exact halg (P 1) (P 2) (P 3) (P 4) (P 5) E p
      (hP0 1 (by decide)) (hP0 3 (by decide)) (hP0 5 (by decide)) hp0
  have hk1 := Kdisk Q p h6 hQ0 hp0 hp (by rw [hdiv1]; exact h5)
  have hk3 := Kdisk Q (p^3) h6 hQ0 hp3 h3 (by rw [hdiv3]; exact h3)
  rw [hdiv1] at hk1
  rw [hdiv3] at hk3
  rw [split_six p hp]
  change S Q p+S Q (p^3)+S Q (p^5)-3*S Q (p^3)=_
  rw [hk1,hk3] at hKprod
  linear_combination hKprod

private def ell (n : ℕ) (z : ℂ) : ℂ :=
  Complex.log (1+z^(n+1))-Complex.log (1-z^(n+1))

private def dunit (n : ℕ) (z : ℂ) : ℂ :=
  ((n+1 : ℕ) : ℂ)*z^n/(1-(z^2)^(n+1))

private lemma slit_plus (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    (1+z^(n+1)) ∈ Complex.slitPlane := by
  have h := normPow_lt181 hz n
  have hr := Complex.re_le_norm (-(z^(n+1)))
  rw [Complex.neg_re,norm_neg] at hr
  apply Or.inl
  rw [Complex.add_re,Complex.one_re]
  linarith

private lemma slit_minus (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    (1-z^(n+1)) ∈ Complex.slitPlane := by
  have h := normPow_lt181 hz n
  apply Or.inl
  rw [Complex.sub_re,Complex.one_re]
  linarith [Complex.re_le_norm (z^(n+1))]

private lemma ell_deriv (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (ell n) (2*dunit n z) z := by
  have hp : HasDerivAt (fun w : ℂ => w^(n+1)) (((n+1 : ℕ) : ℂ)*z^n) z := by
    simpa using hasDerivAt_pow (n+1) z
  have h := (((hasDerivAt_const z (1:ℂ)).add hp).clog (slit_plus n z hz)).sub
    (((hasDerivAt_const z (1:ℂ)).sub hp).clog (slit_minus n z hz))
  change HasDerivAt (ell n)
    ((0 + ((n+1 : ℕ) : ℂ)*z^n)/(1+z^(n+1)) -
      (0 - ((n+1 : ℕ) : ℂ)*z^n)/(1-z^(n+1))) z at h
  rw [zero_add,zero_sub] at h
  have hplus := Complex.slitPlane_ne_zero (slit_plus n z hz)
  have hminus := Complex.slitPlane_ne_zero (slit_minus n z hz)
  have hd := den_ne181 (z^2) (normPow_lt181 hz 1) n
  have hpow : (z^2)^(n+1)=(z^(n+1))^2 := by
    rw [← pow_mul,Nat.mul_comm 2 (n+1),pow_mul]
  rw [hpow] at hd
  have he : 2*dunit n z =
      ((n+1 : ℕ) : ℂ)*z^n/(1+z^(n+1)) -
        (-(((n+1 : ℕ) : ℂ)*z^n))/(1-z^(n+1)) := by
    unfold dunit
    rw [hpow]
    generalize z^(n+1) = x at hplus hminus hd ⊢
    field_simp [hplus,hminus,hd] <;> ring
  rw [he]
  exact h

private def logTerm (n : ℕ) (t : ℝ) : ℂ :=
  ell n (t:ℂ)-ell n ((t:ℂ)^3)

private def dlogTerm (n : ℕ) (t : ℝ) : ℂ :=
  2*dunit n (t:ℂ)-6*(t:ℂ)^2*dunit n ((t:ℂ)^3)

private lemma dlog_deriv (n : ℕ) (t : ℝ) (ht : |t| < 1) :
    HasDerivAt (logTerm n) (dlogTerm n t) t := by
  have ht' : ‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using ht
  have h3 : HasDerivAt (fun z : ℂ => z^3) (3*(t:ℂ)^2) (t:ℂ) := by
    simpa using hasDerivAt_pow 3 (t:ℂ)
  have h := ((ell_deriv n (t:ℂ) ht').sub
    ((ell_deriv n ((t:ℂ)^3) (normPow_lt181 ht' 2)).comp (t:ℂ) h3)).comp_ofReal
  change HasDerivAt (logTerm n)
    (2*dunit n (t:ℂ)-(2*dunit n ((t:ℂ)^3))*(3*(t:ℂ)^2)) t at h
  convert h using 1 <;> unfold dlogTerm <;> ring

private def major (q : ℝ) (n : ℕ) : ℝ :=
  8*(((n+1 : ℕ) : ℝ)*q^n/(1-q^2))

private lemma dunit_bound (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ q) :
    ‖dunit n z‖ ≤ ((n+1 : ℕ) : ℝ)*q^n/(1-q^2) := by
  have hq2 : q^2 < 1 := pow_lt_one₀ hq hq1 (by decide)
  have hz2 : ‖z^2‖ ≤ q^2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hden : 1-q^2 ≤ ‖1-(z^2)^(n+1)‖ :=
    (sub_le_sub_left hz2 1).trans (denLower181 (z^2) (hz2.trans_lt hq2) n)
  unfold dunit
  rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)*‖z‖^n/(1-q^2) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq2) hden
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity))
      (sub_nonneg.mpr hq2.le)

private lemma dlog_bound (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 q) :
    ‖dlogTerm n t‖ ≤ major q n := by
  let z : ℂ := t
  let b : ℝ := ((n+1 : ℕ) : ℝ)*q^n/(1-q^2)
  have hb : 0 ≤ b := by
    dsimp only [b]
    exact div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hq.le hq1.le))
  have hz : ‖z‖ ≤ q := by
    simpa [z,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
  have hzn : ‖z‖ ≤ 1 := hz.trans hq1.le
  have hz3 : ‖z^3‖ ≤ q := by
    rw [norm_pow]
    have hh : ‖z‖^3 ≤ ‖z‖ := by
      simpa only [pow_one] using (pow_le_pow_of_le_one (norm_nonneg z) hzn (show 1≤3 by decide))
    exact hh.trans hz
  have hz2 : ‖z^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hzn
  have h1 : ‖dunit n z‖ ≤ b := dunit_bound q hq.le hq1 n z hz
  have h3 : ‖dunit n (z^3)‖ ≤ b := dunit_bound q hq.le hq1 n (z^3) hz3
  have h2c : ‖(2:ℂ)‖=2 := by simpa using Complex.norm_natCast 2
  have h6c : ‖(6:ℂ)‖=6 := by simpa using Complex.norm_natCast 6
  change ‖2*dunit n z-6*z^2*dunit n (z^3)‖ ≤ 8*b
  calc
    _ ≤ ‖2*dunit n z‖+‖6*z^2*dunit n (z^3)‖ := norm_sub_le _ _
    _ = 2*‖dunit n z‖+(6*‖z^2‖)*‖dunit n (z^3)‖ := by rw [norm_mul,norm_mul,norm_mul,h2c,h6c]
    _ ≤ 2*b+(6*1)*b := by gcongr
    _ = _ := by ring

private lemma dunit_cont (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    ContinuousAt (dunit n) z := by
  unfold dunit
  exact (show ContinuousAt (fun w : ℂ => ((n+1 : ℕ) : ℂ)*w^n) z by fun_prop).div
    (show ContinuousAt (fun w : ℂ => 1-(w^2)^(n+1)) z by fun_prop)
    (den_ne181 (z^2) (normPow_lt181 hz 1) n)

private lemma dlog_contOn (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ContinuousOn (dlogTerm n) (Icc 0 q) := by
  intro t ht
  have ht' : ‖(t:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2.trans_lt hq1
  have h1 : ContinuousAt (fun t : ℝ => dunit n (t:ℂ)) t :=
    (dunit_cont n (t:ℂ) ht').comp Complex.continuous_ofReal.continuousAt
  have hpow : ContinuousAt (fun s : ℝ => (s:ℂ)^3) t := by fun_prop
  have h3 : ContinuousAt (fun t : ℝ => dunit n ((t:ℂ)^3)) t :=
    (dunit_cont n ((t:ℂ)^3) (normPow_lt181 ht' 2)).comp'
      (f := fun s : ℝ => (s:ℂ)^3) hpow
  have h2 : ContinuousAt (fun t : ℝ => (6:ℂ)*(t:ℂ)^2) t := by fun_prop
  have hc : ContinuousAt (dlogTerm n) t := (h1.const_mul 2).sub (h2.mul h3)
  exact hc.continuousWithinAt

private theorem log_integral (q : ℝ) (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (∫ t in (0:ℝ)..q, dlogTerm n t) = logTerm n q := by
  have hd : ∀ t ∈ uIcc (0:ℝ) q, HasDerivAt (logTerm n) (dlogTerm n t) t := by
    intro t ht
    rw [uIcc_of_le hq.le] at ht
    exact dlog_deriv n t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hq1)
  have hi : IntervalIntegrable (dlogTerm n) volume 0 q := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hq.le] using dlog_contOn q hq hq1 n
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [logTerm,ell,zero_pow (show n+1 ≠ 0 by omega)]

private lemma major_summable (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Summable (major q) := by
  have hqC : ‖(q:ℂ)‖ < 1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hq1
  have h := Dmajor181 ((q:ℂ)^2) (normPow_lt181 hqC 1) hq.le hq1
  have hn : ‖(q:ℂ)^2‖=q^2 := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  rw [hn] at h
  exact h.mul_left 8

private lemma dlog_eval (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∑' n : ℕ, dlogTerm n t) = 2*(psi t^2*psi (t^3)^2) := by
  let p : ℂ := t
  have hp0 : p ≠ 0 := by dsimp only [p]; exact_mod_cast ne_of_gt ht
  have hp : ‖p‖ < 1 := by simpa [p,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using ht1
  have h2 := normPow_lt181 hp 1
  have h3 := normPow_lt181 hp 2
  have h6 := normPow_lt181 hp 5
  have hA := T_summable (p^2) p h2 hp
  have hB := T_summable (p^6) (p^3) h6 h3
  have hfun : (fun n : ℕ => dlogTerm n t) = fun n =>
      (2/p)*(T (p^2) p n-3*T (p^6) (p^3) n) := by
    funext n
    change 2*dunit n p-6*p^2*dunit n (p^3)=_
    unfold dunit T
    rw [show (p^3)^2=p^6 by ring,pow_succ p n,pow_succ (p^3) n]
    field_simp [hp0,den_ne181 (p^2) h2 n,den_ne181 (p^6) h6 n] <;> ring
  rw [hfun,tsum_mul_left,hA.tsum_sub (hB.mul_left 3),tsum_mul_left]
  change 2/p*(S (p^2) p-3*S (p^6) (p^3)) = _
  rw [mixed_lambert p hp hp0]
  change 2/p*(p*psi p^2*psi (p^3)^2)=2*(psi p^2*psi (p^3)^2)
  field_simp [hp0] <;> ring

private lemma exp_ell (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    Complex.exp (ell n z)=(1+z^(n+1))/(1-z^(n+1)) := by
  unfold ell
  rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (slit_plus n z hz)),
    Complex.exp_log (Complex.slitPlane_ne_zero (slit_minus n z hz))]

private lemma phi_ratio (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    phi (-z)=F z/qPochhammerInfinity (-z) z := by
  have hm : F z*qPochhammerInfinity (-z) z=F (z^2) :=
    qPochhammerInfinity_mul_neg z z hz
  have hF := poch_ne181 z z hz hz
  have hN := poch_ne181 z (-z) hz (by simpa using hz)
  rw [phi_euler z hz hz0,← hm]
  field_simp [hF,hN] <;> ring

private theorem log_summable (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ => logTerm n q) := by
  apply ((major_summable q hq hq1).mul_right q).of_norm_bounded
  intro n
  rw [← log_integral q hq hq1 n]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := q) (C := major q n) (f := dlogTerm n) (by
      intro t ht
      rw [uIoc_of_le hq.le] at ht
      exact dlog_bound q hq hq1 n t ⟨ht.1.le,ht.2⟩)
  simpa [abs_of_pos hq] using hb


private theorem integral_series (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, logTerm n q) =
      (2:ℂ) *
        ∫ t in (0:ℝ)..q, psi t^2*psi (t^3)^2 := by
  let μ := volume.restrict (Ioc 0 q)
  have hint (n : ℕ) : Integrable (dlogTerm n) μ := by
    have hi : IntervalIntegrable (dlogTerm n) volume 0 q := by
      apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hq.le] using dlog_contOn q hq hq1 n
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le).1 hi
  have hmajor := major_summable q hq hq1
  have hnormint : Summable (fun n : ℕ => ∫ t, ‖dlogTerm n t‖ ∂μ) := by
    apply (hmajor.mul_right q).of_nonneg_of_le
    · intro n
      exact integral_nonneg (fun _ => norm_nonneg _)
    · intro n
      change (∫ t in Ioc 0 q, ‖dlogTerm n t‖) ≤ major q n * q
      rw [← intervalIntegral.integral_of_le hq.le]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := q) (C := major q n) (f := fun t => ‖dlogTerm n t‖) (by
          intro t ht
          rw [uIoc_of_le hq.le] at ht
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact dlog_bound q hq hq1 n t ⟨ht.1.le,ht.2⟩)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hq] at hb
      exact (le_abs_self _).trans hb
  have hsum := integral_tsum_of_summable_integral_norm hint hnormint
  have hlog : (∑' n : ℕ, ∫ t, dlogTerm n t ∂μ) = ∑' n : ℕ, logTerm n q := by
    apply tsum_congr
    intro n
    change (∫ t in Ioc 0 q, dlogTerm n t) = _
    rw [← intervalIntegral.integral_of_le hq.le, log_integral q hq hq1 n]
  rw [hlog] at hsum
  rw [hsum]
  have hEq : (fun t : ℝ => ∑' n : ℕ, dlogTerm n t) =ᵐ[μ]
      fun t => (2:ℂ) *
        (psi t^2*psi (t^3)^2) := by
    apply (ae_restrict_iff' measurableSet_Ioc).2
    filter_upwards with t ht
    exact dlog_eval t ht.1 (ht.2.trans_lt hq1)
  rw [integral_congr_ae hEq, MeasureTheory.integral_const_mul]
  change _ = _ * (∫ t in (0:ℝ)..q, psi t^2*psi (t^3)^2)
  rw [intervalIntegral.integral_of_le hq.le]




/-- Entry 14.3.1: `entry_14_3_1` holds for all parameters. -/
theorem entry_14_3_1 (q : ℝ) : RNotes.PartI.Chapter14.entry_14_3_1 q := by
  unfold RNotes.PartI.Chapter14.entry_14_3_1
  rintro ⟨hq,hq1⟩
  let p : ℂ := q
  have hp0 : p ≠ 0 := by dsimp only [p]; exact_mod_cast ne_of_gt hq
  have hp : ‖p‖ < 1 := by simpa [p,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hq1
  have h3 := normPow_lt181 hp 2
  have hp3 := pow_ne_zero 3 hp0
  have hs := log_summable q hq hq1
  have hprod : HasProd (fun n : ℕ => Complex.exp (logTerm n q))
      (Complex.exp (∑' n : ℕ, logTerm n q)) := hs.hasSum.cexp
  have hA : HasProd (qPochhammerFactor p p) (F p) := qPochhammer_converges p p hp
  have hB : HasProd (qPochhammerFactor (-(p^3)) (p^3))
      (qPochhammerInfinity (-(p^3)) (p^3)) := qPochhammer_converges _ _ h3
  have hC : HasProd (qPochhammerFactor (-p) p) (qPochhammerInfinity (-p) p) :=
    qPochhammer_converges _ _ hp
  have hD : HasProd (qPochhammerFactor (p^3) (p^3)) (F (p^3)) :=
    qPochhammer_converges _ _ h3
  have he : (fun n : ℕ => Complex.exp (logTerm n q)*qPochhammerFactor p p n*
      qPochhammerFactor (-(p^3)) (p^3) n) =
      (fun n : ℕ => qPochhammerFactor (-p) p n*qPochhammerFactor (p^3) (p^3) n) := by
    funext n
    change Complex.exp (ell n p-ell n (p^3))*qPochhammerFactor p p n*
      qPochhammerFactor (-(p^3)) (p^3) n = _
    rw [Complex.exp_sub,exp_ell n p hp,exp_ell n (p^3) h3]
    simp only [qPochhammerFactor,← pow_succ',neg_mul,sub_neg_eq_add]
    have h1 := Complex.slitPlane_ne_zero (slit_minus n p hp)
    have h2 := Complex.slitPlane_ne_zero (slit_minus n (p^3) h3)
    have h4 := Complex.slitPlane_ne_zero (slit_plus n (p^3) h3)
    field_simp [h1,h2,h4] <;> ring
  have hleft := (hprod.mul hA).mul hB
  change HasProd (fun n : ℕ => Complex.exp (logTerm n q)*qPochhammerFactor p p n*
      qPochhammerFactor (-(p^3)) (p^3) n) _ at hleft
  rw [he] at hleft
  have hval : Complex.exp (∑' n : ℕ, logTerm n q)*F p*qPochhammerInfinity (-(p^3)) (p^3) =
      qPochhammerInfinity (-p) p*F (p^3) :=
    hleft.unique (hC.mul hD)
  have hF : F p ≠ 0 := poch_ne181 p p hp hp
  have hN : qPochhammerInfinity (-p) p ≠ 0 := poch_ne181 p (-p) hp (by simpa using hp)
  have hN3 : qPochhammerInfinity (-(p^3)) (p^3) ≠ 0 :=
    poch_ne181 (p^3) (-(p^3)) h3 (by simpa using h3)
  have alg (a b c d e : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
      (h : e*a*d=b*c) : (c/d)/(a/b)=e := by
    field_simp [ha,hb,hd] <;> linear_combination -h
  change phi (-(p^3))/phi (-p) = _
  rw [phi_ratio (p^3) h3 hp3,phi_ratio p hp hp0,← integral_series q hq hq1]
  exact alg _ _ _ _ _ hF hN hN3 hval

end

end RNotes.PartI.Chapter14.Entry_14_3_1


