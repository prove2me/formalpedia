-- Prove2me | Definitions.hex_18.hex_8d.Def_RNotes_PartI_Chapter18_Entry_18_2_15
-- name    : RNotes_PartI_Chapter18_Entry_18_2_15
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:07:10.187539+00:00
-- url     : https://prove2.me/theorems/188dd772-f14e-57b8-9e37-5375912ddf6a
-- title:
--   Lost Notebook formalization support module PartI.Chapter18.Entry_18_2_15
-- statement:
--   Support module `RNotes.PartI.Chapter18.Entry_18_2_15` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 98 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter18.Entry_18_2_15 of the rnote repository at 10f18208.

import Definitions.hex_8a.hex_aa.Def_RNotes_PartI_Chapter18_Statements
import Definitions.hex_30.hex_54.Def_RNotes_PartI_Chapter18_Entry_18_2_12
import Definitions.hex_b3.hex_e7.Def_RNotes_PartI_Chapter18_Entry_18_2_13
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Definitions.hex_04.hex_ec.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAddition
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 18.2.15

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 18.2.15.
The statement is the proposition `RNotes.PartI.Chapter18.entry15` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter18.Entry_18_2_15

open RNotes RNotes.PartI.Chapter18


open Filter
open scoped Topology BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup
open RNotes.PartII.Chapter01.QPochhammerLogDerivative

noncomputable section

/-! The geometric-series and logarithmic-derivative helpers below are
local copies of the pinned Entry 18.2.1 proof. -/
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

private lemma orbitZero181 (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (m : ℤ) :
    thetaPair212 Q (Q^m) = 0 := by
  have hh := orbit_predicate_transport212 Q 1 hQ0 one_ne_zero
    (fun w => thetaPair212 Q w = 0) (by
      intro w hw
      change thetaPair212 Q (Q*w) = 0 ↔ thetaPair212 Q w = 0
      rw [thetaPair_shift212 Q w hQ hQ0 hw]
      simp [hw]) m
  simpa only [mul_one] using hh.mpr (thetaPair_one212 Q hQ)


/-! ## A square identity from the removable pole of theta addition

Multiplying the addition formula by (1-z) eliminates its pole at z=1.
Differentiate the cleared identity logarithmically and then differentiate
once more at 1.  This needs no singular logarithmic derivative at 1.
-/

private abbrev B := thetaPair212
private abbrev L := thetaLog212

private def Ann (Q z : ℂ) : Prop :=
  z ≠ 0 ∧ ‖Q*z‖ < 1 ∧ ‖Q/z‖ < 1

private def Reg (Q z : ℂ) : Prop := Ann Q z ∧ z ≠ 1

private def C (Q z : ℂ) : ℂ :=
  qPochhammerInf (Q*z) Q * qPochhammerInf (Q/z) Q

private def V (Q z : ℂ) : ℂ := H181 Q (Q*z)-H181 Q (Q/z)

private lemma ann_eventually (Q z : ℂ) (hz : Ann Q z) :
    ∀ᶠ u in 𝓝 z, Ann Q u := by
  have hc : ContinuousAt (fun u : ℂ => Q*u) z :=
    continuousAt_const.mul continuousAt_id
  have hd : ContinuousAt (fun u : ℂ => Q/u) z :=
    continuousAt_const.div continuousAt_id hz.1
  filter_upwards [evNe181 continuousAt_id hz.1, evNorm181 hc hz.2.1,
    evNorm181 hd hz.2.2] with u hu h1 h2
  exact ⟨hu,h1,h2⟩

private lemma reg_eventually (Q z : ℂ) (hz : Reg Q z) :
    ∀ᶠ u in 𝓝 z, Reg Q u := by
  filter_upwards [ann_eventually Q z hz.1, evNe181 continuousAt_id hz.2] with u hu h1
  exact ⟨hu,h1⟩

private lemma reg_scaled_eventually (Q c : ℂ) (hc : Reg Q c) :
    ∀ᶠ z in 𝓝 (1:ℂ), Reg Q (c*z) := by
  have h : ContinuousAt (fun z : ℂ => c*z) 1 := continuousAt_const.mul continuousAt_id
  have ht : Tendsto (fun z : ℂ => c*z) (𝓝 (1:ℂ)) (𝓝 c) := by
    simpa only [mul_one] using h.tendsto
  exact ht (reg_eventually Q c hc)

private lemma C_ne (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : Ann Q z) :
    C Q z ≠ 0 :=
  mul_ne_zero (poch_ne181 Q (Q*z) hQ hz.2.1) (poch_ne181 Q (Q/z) hQ hz.2.2)

private lemma B_ne (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : Reg Q z) :
    B Q z ≠ 0 := by
  change thetaPair212 Q z ≠ 0
  rw [thetaPair_head212 Q z hQ]
  change (1-z)*C Q z ≠ 0
  exact mul_ne_zero (sub_ne_zero.mpr hz.2.symm) (C_ne Q z hQ hz.1)

private lemma avoids (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : Reg Q z) : ∀ m : ℤ, z ≠ Q^m := by
  intro m hm
  have h := B_ne Q z hQ hz
  change thetaPair212 Q z ≠ 0 at h
  apply h
  rw [hm, orbitZero181 Q hQ hQ0 m]

private lemma V_deriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : Ann Q z) :
    HasDerivAt (V Q)
      (Q*D181 Q (Q*z)+(Q/z^2)*D181 Q (Q/z)) z := by
  have hd₁ : HasDerivAt (fun u : ℂ => Q*u) Q z := by
    first | exact (hasDerivAt_id z).const_mul Q | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
  have hd₂ : HasDerivAt (fun u : ℂ => Q/u) (Q * -(z^2)⁻¹) z := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hz.1).const_mul Q
  have ha := (Hderiv181 Q (Q*z) hQ hz.2.1).comp z hd₁
  have hb := (Hderiv181 Q (Q/z) hQ hz.2.2).comp z hd₂
  convert ha.sub hb using 1 <;> (try rfl) <;> simp only [V, Function.comp_def,div_eq_mul_inv] <;> ring

private lemma L_deriv (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : Reg Q z) :
    HasDerivAt (L Q)
      (1/(1-z)^2+Q*D181 Q (Q*z)+(Q/z^2)*D181 Q (Q/z)) z := by
  have ha : HasDerivAt (fun u : ℂ => u/(1-u)) (1/(1-z)^2) z := by
    have hd : HasDerivAt (fun u : ℂ => u) 1 z := hasDerivAt_id z
    have hs : HasDerivAt (fun u : ℂ => 1-u) (-1) z := by
      first | exact (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z) | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp at hsimpa_aux ⊢; exact hsimpa_aux) | (convert (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z) using 2 <;> first | rfl | (funext n; simp) | simp) | simpa using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)
    have hh : HasDerivAt (fun u : ℂ => u/(1-u))
        ((1*(1-z)-z*(-1))/(1-z)^2) z :=
      hd.div hs (sub_ne_zero.mpr hz.2.symm)
    rw [show (1:ℂ)*(1-z)-z*(-1)=1 by ring] at hh
    exact hh
  have he : L Q =ᶠ[𝓝 z] (fun u => u/(1-u)+V Q u) := by
    filter_upwards [reg_eventually Q z hz] with u hu
    change thetaLog212 Q u = u/(1-u)+V Q u
    unfold V
    rw [thetaLogHead181 Q u hQ hQ0 hu.1.1 hu.2 hu.1.2.1 hu.1.2.2]
    ring
  have h := (ha.add (V_deriv Q z hQ hz.1)).congr_of_eventuallyEq he
  convert h using 1 <;> (try rfl) <;> ring

private lemma L_scaled (Q c z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : Reg Q (c*z)) :
    HasDerivAt (fun u => L Q (c*u)) (c*deriv (L Q) (c*z)) z := by
  have hc : HasDerivAt (fun u : ℂ => c*u) c z := by
    first | exact (hasDerivAt_id z).const_mul c | (have hsimpa_aux := (hasDerivAt_id z).const_mul c; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul c; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul c) | simpa only [mul_one] using (hasDerivAt_id z).const_mul c
  have h := ((L_deriv Q (c*z) hQ hQ0 hz).differentiableAt.hasDerivAt).comp z hc
  convert h using 1 <;> (try rfl) <;> (try simp only [Function.comp_def]) <;> ring

/-! A scaled derivative is recorded as a*f(z)/z. The product and quotient
rules then add and subtract the scalar coefficients. -/

private lemma coef_const (a z : ℂ) :
    HasDerivAt (fun _ : ℂ => a) (0*a/z) z := by
  simpa using hasDerivAt_const z a

private lemma coef_mul {f g : ℂ → ℂ} {a b z : ℂ}
    (hf : HasDerivAt f (a*f z/z) z) (hg : HasDerivAt g (b*g z/z) z) :
    HasDerivAt (fun u => f u*g u) ((a+b)*(f z*g z)/z) z := by
  convert hf.mul hg using 1 <;> (try rfl) <;> ring

private lemma coef_div {f g : ℂ → ℂ} {a b z : ℂ} (hz : z ≠ 0)
    (hf : HasDerivAt f (a*f z/z) z) (hg : HasDerivAt g (b*g z/z) z)
    (hg0 : g z ≠ 0) :
    HasDerivAt (fun u => f u/g u) ((a-b)*(f z/g z)/z) z := by
  convert hf.div hg hg0 using 1 <;> (try rfl) <;> field_simp [hz,hg0] <;> ring

private lemma coef_B (Q c z : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0)
    (hc : Reg Q (c*z)) :
    HasDerivAt (fun u => B Q (c*u)) ((-L Q (c*z))*B Q (c*z)/z) z := by
  have hd : HasDerivAt (fun u : ℂ => c*u) c z := by
    first | exact (hasDerivAt_id z).const_mul c | (have hsimpa_aux := (hasDerivAt_id z).const_mul c; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul c; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul c) | simpa only [mul_one] using (hasDerivAt_id z).const_mul c
  have h := (thetaPair_differentiableAt212 Q (c*z) hQ hc.1.1).hasDerivAt.comp z hd
  convert h using 1 <;> (try rfl)
  unfold L thetaLog212
  rw [logDeriv_apply]
  field_simp [B_ne Q (c*z) hQ hc,hz] <;> ring

private lemma coef_C (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : Ann Q z) : HasDerivAt (C Q) ((-V Q z)*C Q z/z) z := by
  have hd : DifferentiableAt ℂ (C Q) z := by
    exact ((poch_differentiable212 Q hQ (Q*z)).comp z
      ((differentiableAt_const Q).mul differentiableAt_id)).mul
      ((poch_differentiable212 Q hQ (Q/z)).comp z
        ((differentiableAt_const Q).div differentiableAt_id hz.1))
  have he := pairLogScaled181 Q Q z hQ hQ0 hQ0 hz.1 hz.2.1 hz.2.2
  change -z*logDeriv (C Q) z = V Q z at he
  have hcoef : deriv (C Q) z = (-V Q z)*C Q z/z := by
    rw [← he,logDeriv_apply]
    field_simp [C_ne Q z hQ hz,hz.1] <;> ring
  rw [← hcoef]
  exact hd.hasDerivAt

private theorem square_addition (Q x y : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hx : Reg Q x) (hy : Reg Q y) (hxy : Reg Q (x*y)) :
    (1/2+L Q x+L Q y-L Q (x*y))^2 =
      x*deriv (L Q) x+y*deriv (L Q) y+(x*y)*deriv (L Q) (x*y)+
        1/4-6*Q*D181 Q Q := by
  let E := qPochhammerInf Q Q
  let M : ℂ → ℂ := fun z => L Q x+L Q y+V Q z-L Q ((x*y)*z)
  let N : ℂ → ℂ := fun z => V Q z-L Q (x*z)-L Q (y*z)+L Q ((x*y)*z)
  let J : ℂ → ℂ := fun z => 1+(1-z)*M z
  let K : ℂ → ℂ := fun z =>
    E^2*B Q (x*y)*B Q (x*z)*B Q (y*z)/
      (B Q x*B Q y*C Q z*B Q ((x*y)*z))
  have h1 : Ann Q 1 := ⟨one_ne_zero, by simpa using hQ, by simpa using hQ⟩
  have hE : E ≠ 0 := poch_ne181 Q Q hQ hQ
  have hBx := B_ne Q x hQ hx
  have hBy := B_ne Q y hQ hy
  have hBxy := B_ne Q (x*y) hQ hxy
  have hJ1 : J 1 = 1 := by simp [J]
  have hC1 : C Q 1 = E^2 := by simp [C,E,pow_two]
  have hK1 : K 1 = 1 := by
    dsimp only [K]
    simp only [mul_one,hC1]
    field_simp [hE,hBx,hBy,hBxy] <;> ring
  have hnear := ann_eventually Q 1 h1
  have hxnear := reg_scaled_eventually Q x hx
  have hynear := reg_scaled_eventually Q y hy
  have hxynear := reg_scaled_eventually Q (x*y) hxy
  have hEq : J =ᶠ[𝓝 (1:ℂ)] K := by
    filter_upwards [hnear,hxnear,hynear,hxynear] with z hz hxz hyz hxyz
    by_cases hz1 : z=1
    · subst z
      exact hJ1.trans hK1.symm
    · have hreg : Reg Q z := ⟨hz,hz1⟩
      have hden : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm (show z ≠ 1 from hz1))
      have h := theta_addition212 Q x y z hQ hQ0 hx.1.1 hy.1.1 hz.1
        (avoids Q x hQ hQ0 hx) (avoids Q y hQ hQ0 hy)
        (avoids Q z hQ hQ0 hreg) (avoids Q (y*z) hQ hQ0 hyz)
        (avoids Q (x*y*z) hQ hQ0 hxyz)
      have hl : thetaLog212 Q z = z/(1-z)+V Q z := by
        unfold V
        rw [thetaLogHead181 Q z hQ hQ0 hz.1 hz1 hz.2.1 hz.2.2]
        ring
      rw [hl, thetaPair_head212 Q z hQ] at h
      change 1+L Q x+L Q y+(z/(1-z)+V Q z)-L Q ((x*y)*z) =
        E^2*B Q (x*y)*B Q (x*z)*B Q (y*z)/
          (B Q x*B Q y*((1-z)*C Q z)*B Q ((x*y)*z)) at h
      have hf : 1+L Q x+L Q y+(z/(1-z)+V Q z)-L Q ((x*y)*z) =
          K z/(1-z) := by
        rw [h]
        dsimp only [K]
        field_simp [hden,hBx,hBy,C_ne Q z hQ hz,B_ne Q _ hQ hxyz] <;> ring
      calc
        J z = (1+L Q x+L Q y+(z/(1-z)+V Q z)-L Q ((x*y)*z))*(1-z) := by
          dsimp only [J,M]
          field_simp [hden] <;> ring
        _ = K z := by rw [hf]; field_simp [hden]
  have hMd (z : ℂ) (hz : Ann Q z) (hxyz : Reg Q ((x*y)*z)) :
      DifferentiableAt ℂ M z := by
    exact ((differentiableAt_const (L Q x+L Q y)).add
      (V_deriv Q z hQ hz).differentiableAt).sub
      (L_scaled Q (x*y) z hQ hQ0 hxyz).differentiableAt
  have hMa : AnalyticAt ℂ M 1 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [hnear,hxynear] with z hz hxyz
    exact hMd z hz hxyz
  have hKd (z : ℂ) (hz : Ann Q z) (hxz : Reg Q (x*z))
      (hyz : Reg Q (y*z)) (hxyz : Reg Q ((x*y)*z)) :
      HasDerivAt K (N z*K z/z) z := by
    have ha := coef_mul (coef_mul (coef_const (E^2*B Q (x*y)) z)
      (coef_B Q x z hQ hz.1 hxz)) (coef_B Q y z hQ hz.1 hyz)
    have hb := coef_mul (coef_mul (coef_const (B Q x*B Q y) z)
      (coef_C Q z hQ hQ0 hz)) (coef_B Q (x*y) z hQ hz.1 hxyz)
    have hb0 : (B Q x*B Q y*C Q z*B Q ((x*y)*z)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hBx hBy) (C_ne Q z hQ hz))
        (B_ne Q _ hQ hxyz)
    have hd := coef_div hz.1 ha hb hb0
    convert hd using 1 <;> simp only [K,N] <;> ring
  have hde : (fun z => z*(-M z+(1-z)*deriv M z)) =ᶠ[𝓝 (1:ℂ)]
      (fun z => J z*N z) := by
    filter_upwards [hEq,hEq.deriv,hnear,hxnear,hynear,hxynear] with z he hd hz hxz hyz hxyz
    have hJd : HasDerivAt J (-M z+(1-z)*deriv M z) z := by
      have hs : HasDerivAt (fun t : ℂ => 1-t) (-1) z := by
        first | exact (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z) | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z); simp at hsimpa_aux ⊢; exact hsimpa_aux) | (convert (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z) using 2 <;> first | rfl | (funext n; simp) | simp) | simpa using (hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)
      have hj : HasDerivAt J (0+((-1)*M z+(1-z)*deriv M z)) z :=
        (hasDerivAt_const z (1:ℂ)).add (hs.mul (hMd z hz hxyz).hasDerivAt)
      convert hj using 1 <;> ring
    calc
      z*(-M z+(1-z)*deriv M z) = z*deriv J z := by rw [hJd.deriv]
      _ = z*deriv K z := by rw [hd]
      _ = J z*N z := by
        rw [(hKd z hz hxz hyz hxyz).deriv,he]
        field_simp [hz.1] <;> ring
  let a := 2*Q*D181 Q Q-(x*y)*deriv (L Q) (x*y)
  let b := 2*Q*D181 Q Q-x*deriv (L Q) x-y*deriv (L Q) y+
    (x*y)*deriv (L Q) (x*y)
  have hv : HasDerivAt (V Q) (2*Q*D181 Q Q) 1 := by
    convert V_deriv Q 1 hQ h1 using 1 <;> simp <;> ring
  have hscale (c : ℂ) (hc : Reg Q c) :
      HasDerivAt (fun z => L Q (c*z)) (c*deriv (L Q) c) 1 := by
    simpa only [mul_one] using L_scaled Q c 1 hQ hQ0 (by simpa only [mul_one] using hc)
  have hm : HasDerivAt M a 1 := by
    have hh := ((hasDerivAt_const (1:ℂ) (L Q x+L Q y)).add hv).sub
      (hscale (x*y) hxy)
    convert hh using 1 <;> (try rfl) <;> simp only [M,a,zero_add]
  have hn : HasDerivAt N b 1 := by
    exact ((hv.sub (hscale x hx)).sub (hscale y hy)).add (hscale (x*y) hxy)
  have hJd : HasDerivAt J (-M 1) 1 := by
    have hh := (hasDerivAt_const (1:ℂ) (1:ℂ)).add
      (((hasDerivAt_const (1:ℂ) (1:ℂ)).sub (hasDerivAt_id (1:ℂ))).mul hm)
    convert hh using 1 <;> (try rfl) <;> simp [J]
  have hN1 : N 1 = -M 1 := by
    simp only [N,M,V,mul_one,div_one,sub_self,zero_sub,add_zero]
    ring
  have hM1 : M 1 = L Q x+L Q y-L Q (x*y) := by simp [M,V]
  have hleft : HasDerivAt (fun z => z*(-M z+(1-z)*deriv M z)) (-M 1-2*a) 1 := by
    have hh := (hasDerivAt_id (1:ℂ)).mul
      (hm.neg.add (((hasDerivAt_const (1:ℂ) (1:ℂ)).sub
        (hasDerivAt_id (1:ℂ))).mul hMa.deriv.differentiableAt.hasDerivAt))
    convert hh using 1 <;> (try rfl) <;> simp [hm.deriv] <;> ring
  have hright := hJd.mul hn
  have he := (hleft.congr_of_eventuallyEq hde.symm).deriv.symm.trans hright.deriv
  rw [hJ1,hN1,hM1] at he
  dsimp only [a,b] at he
  linear_combination -he

private def w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private theorem wprim : IsPrimitiveRoot w 7 := by
  simpa [w] using (Complex.isPrimitiveRoot_exp 7 (by decide : (7:ℕ) ≠ 0))

private theorem w7 : w^7=1 := wprim.pow_eq_one

private theorem w0 : w ≠ 0 := by
  intro h
  have h' := w7
  rw [h] at h'
  norm_num at h'

private theorem wcycl : 1+w+w^2+w^3+w^4+w^5+w^6=0 := by
  have h := wprim.geom_sum_eq_zero (by decide : 1 < 7)
  norm_num [Finset.sum_range_succ] at h
  linear_combination h

private theorem wnorm : ‖w‖=1 := by
  have h : ‖w‖^7=1 := by rw [← norm_pow,w7,norm_one]
  by_cases hlt : ‖w‖ < 1
  · have hp := pow_lt_one₀ (norm_nonneg w) hlt (by decide : (7:ℕ) ≠ 0)
    linarith
  · have hle : 1 ≤ ‖w‖ := le_of_not_gt hlt
    have hpow : ‖w‖ ≤ ‖w‖^7 := by
      calc
        ‖w‖ = ‖w‖^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hle (by decide : 1 ≤ 7)
    linarith

private theorem wpowmod (n : ℕ) : w^n=w^(n%7) := by
  calc
    _ = w^(7*(n/7)+n%7) := by congr 1; omega
    _ = _ := by rw [pow_add,pow_mul,w7,one_pow,one_mul]

private theorem wpair (j k : ℕ) (hjk : j+k=7) : w^j*w^k=1 := by
  rw [← pow_add,hjk,w7]

private def G : ℂ := w+w^2+w^4-w^3-w^5-w^6

private theorem Gsq : G^2= -7 := by
  unfold G
  linear_combination (-6+w-w^3+2*w^4+w^5)*w7+wcycl

private theorem Gne : G ≠ 0 := by
  intro h
  have he := Gsq
  rw [h] at he
  norm_num at he

private theorem rootChar (n : ℕ) :
    w^n-w^(6*n)+w^(2*n)-w^(5*n)-(w^(3*n)-w^(4*n)) =
      G*(chi7 n:ℂ) := by
  rw [wpowmod n,wpowmod (6*n),wpowmod (2*n),wpowmod (5*n),
    wpowmod (3*n),wpowmod (4*n)]
  have hm := Nat.mod_lt n (by decide : 0<7)
  interval_cases h : n%7
  · have h6 : (6*n)%7=0 := by omega
    have h2 : (2*n)%7=0 := by omega
    have h5 : (5*n)%7=0 := by omega
    have h3 : (3*n)%7=0 := by omega
    have h4 : (4*n)%7=0 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=6 := by omega
    have h2 : (2*n)%7=2 := by omega
    have h5 : (5*n)%7=5 := by omega
    have h3 : (3*n)%7=3 := by omega
    have h4 : (4*n)%7=4 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=5 := by omega
    have h2 : (2*n)%7=4 := by omega
    have h5 : (5*n)%7=3 := by omega
    have h3 : (3*n)%7=6 := by omega
    have h4 : (4*n)%7=1 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=4 := by omega
    have h2 : (2*n)%7=6 := by omega
    have h5 : (5*n)%7=1 := by omega
    have h3 : (3*n)%7=2 := by omega
    have h4 : (4*n)%7=5 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=3 := by omega
    have h2 : (2*n)%7=1 := by omega
    have h5 : (5*n)%7=6 := by omega
    have h3 : (3*n)%7=5 := by omega
    have h4 : (4*n)%7=2 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=2 := by omega
    have h2 : (2*n)%7=3 := by omega
    have h5 : (5*n)%7=4 := by omega
    have h3 : (3*n)%7=1 := by omega
    have h4 : (4*n)%7=6 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring
  · have h6 : (6*n)%7=1 := by omega
    have h2 : (2*n)%7=5 := by omega
    have h5 : (5*n)%7=2 := by omega
    have h3 : (3*n)%7=4 := by omega
    have h4 : (4*n)%7=3 := by omega
    norm_num [h,h6,h2,h5,h3,h4,chi7,G] <;> ring

private theorem diskPow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private theorem Hsummable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => z^(n+1)/(1-Q^(n+1))) := by
  have hg := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
    (1/(1-‖Q‖))
  apply hg.of_norm_bounded
  intro n
  have hp : ‖Q‖^(n+1) ≤ ‖Q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
  have hd := norm_sub_norm_le (1:ℂ) (Q^(n+1))
  rw [norm_one,norm_pow] at hd
  have hd' : 1-‖Q‖ ≤ ‖1-Q^(n+1)‖ := by linarith
  rw [norm_div,norm_pow]
  calc
    _ ≤ ‖z‖^(n+1)/(1-‖Q‖) :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) hd'
    _ ≤ ‖z‖^n/(1-‖Q‖) := div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (norm_nonneg z) hz.le (by omega)) (by linarith)
    _ = _ := by ring


/-! ## Seventh roots and the two Lambert sums -/

private lemma root_reg (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j)
    (hj7 : j < 7) : Reg q (w^j) := by
  refine ⟨⟨pow_ne_zero _ w0, ?_, ?_⟩, ?_⟩
  · simpa [norm_mul,norm_pow,wnorm] using hq
  · simpa [norm_div,norm_pow,wnorm] using hq
  · exact wprim.pow_ne_one_of_pos_of_lt (by omega : j ≠ 0) hj7

private lemma root_quot (q : ℂ) (j k : ℕ) (hjk : j+k=7) :
    q/(w^j)=q*w^k := by
  apply (div_eq_iff (pow_ne_zero j w0)).2
  calc
    q = q*(w^j*w^k) := by rw [wpair j k hjk,mul_one]
    _ = _ := by ring

private lemma root_head (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (j k : ℕ) (hj : 0 < j) (hj7 : j < 7) (hjk : j+k=7) :
    L q (w^j) = w^j/(1-w^j)+H181 q (q*w^j)-H181 q (q*w^k) := by
  have hr := root_reg q hq j hj hj7
  change thetaLog212 q (w^j) = w^j/(1-w^j)+H181 q (q*w^j)-H181 q (q*w^k)
  rw [thetaLogHead181 q (w^j) hq hq0 hr.1.1 hr.2 hr.1.2.1 hr.1.2.2,
    root_quot q j k hjk]

private def S (q : ℂ) : ℂ :=
  ∑' n : ℕ, (chi7 (n+1):ℂ)*q^(n+1)/(1-q^(n+1))

private def W (q : ℂ) : ℂ :=
  ∑' n : ℕ, (principal7 (n+1):ℂ)*((n+1:ℕ):ℂ)*q^(n+1)/(1-q^(n+1))

private lemma root_const :
    1/2+w/(1-w)+w^2/(1-w^2)-w^3/(1-w^3)=G/2 := by
  have h1 : 1-w ≠ 0 := sub_ne_zero.mpr (by
    have h := wprim.pow_ne_one_of_pos_of_lt (by decide : (1:ℕ) ≠ 0) (by decide : 1<7)
    simpa only [pow_one] using h.symm)
  have h2 : 1-w^2 ≠ 0 := sub_ne_zero.mpr
    (wprim.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ) ≠ 0) (by decide : 2<7)).symm
  have h3 : 1-w^3 ≠ 0 := sub_ne_zero.mpr
    (wprim.pow_ne_one_of_pos_of_lt (by decide : (3:ℕ) ≠ 0) (by decide : 3<7)).symm
  let d := (1-w)*(1-w^2)*(1-w^3)
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  apply mul_right_cancel₀ hd
  calc
    _ = (d+2*w*(1-w^2)*(1-w^3)+2*w^2*(1-w)*(1-w^3)-
      2*w^3*(1-w)*(1-w^2))/2 := by
        dsimp [d]
        field_simp [h1,h2,h3] <;> ring
    _ = _ := by
      dsimp [d,G]
      linear_combination (1/2:ℂ)*(1-w+w^2-4*w^3+3*w^4+w^5-w^6)*wcycl

private lemma root_dconst :
    w/(1-w)^2+w^2/(1-w^2)^2+w^3/(1-w^3)^2 = -2 := by
  have h1 : 1-w ≠ 0 := sub_ne_zero.mpr (by
    have h := wprim.pow_ne_one_of_pos_of_lt (by decide : (1:ℕ) ≠ 0) (by decide : 1<7)
    simpa only [pow_one] using h.symm)
  have h2 : 1-w^2 ≠ 0 := sub_ne_zero.mpr
    (wprim.pow_ne_one_of_pos_of_lt (by decide : (2:ℕ) ≠ 0) (by decide : 2<7)).symm
  have h3 : 1-w^3 ≠ 0 := sub_ne_zero.mpr
    (wprim.pow_ne_one_of_pos_of_lt (by decide : (3:ℕ) ≠ 0) (by decide : 3<7)).symm
  let d := (1-w)^2*(1-w^2)^2*(1-w^3)^2
  have hd : d ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1)
    (pow_ne_zero _ h2)) (pow_ne_zero _ h3)
  apply mul_right_cancel₀ hd
  calc
    _ = w*(1-w^2)^2*(1-w^3)^2+w^2*(1-w)^2*(1-w^3)^2+
      w^3*(1-w)^2*(1-w^2)^2 := by
        dsimp [d]
        field_simp [h1,h2,h3] <;> ring
    _ = _ := by
      dsimp [d]
      linear_combination (2-5*w+2*w^2+2*w^3+2*w^4-5*w^5+2*w^6)*wcycl

private lemma root_norm (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    ‖q*w^j‖ < 1 := by simpa [norm_mul,norm_pow,wnorm] using hq

private lemma root_Hsum (q : ℂ) (hq : ‖q‖ < 1) :
    (H181 q (q*w^1)-H181 q (q*w^6))+
    (H181 q (q*w^2)-H181 q (q*w^5))-
    (H181 q (q*w^3)-H181 q (q*w^4))=G*S q := by
  let f (j n : ℕ) : ℂ := (q*w^j)^(n+1)/(1-q^(n+1))
  have hs (j : ℕ) : Summable (f j) := Hsummable q _ hq (root_norm q hq j)
  have hsum := (((hs 1).hasSum.sub (hs 6).hasSum).add
    ((hs 2).hasSum.sub (hs 5).hasSum)).sub ((hs 3).hasSum.sub (hs 4).hasSum)
  have hterm (n : ℕ) : (f 1 n-f 6 n)+(f 2 n-f 5 n)-(f 3 n-f 4 n)=
      G*((chi7 (n+1):ℂ)*q^(n+1)/(1-q^(n+1))) := by
    dsimp only [f]
    simp only [mul_pow,← pow_mul]
    linear_combination (q^(n+1)/(1-q^(n+1)))*rootChar (n+1)
  have hh : HasSum (fun n : ℕ => G*((chi7 (n+1):ℂ)*q^(n+1)/(1-q^(n+1))))
      ((H181 q (q*w^1)-H181 q (q*w^6))+
        (H181 q (q*w^2)-H181 q (q*w^5))-
        (H181 q (q*w^3)-H181 q (q*w^4))) :=
    hsum.congr_fun (fun n => (hterm n).symm)
  have he := hh.tsum_eq
  rw [tsum_mul_left] at he
  exact he.symm

private lemma root_logsum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    1/2+L q w+L q (w^2)-L q (w^3) = G/2*(1+2*S q) := by
  have h1 := root_head q hq hq0 1 6 (by decide) (by decide) (by decide)
  have h2 := root_head q hq hq0 2 5 (by decide) (by decide) (by decide)
  have h3 := root_head q hq hq0 3 4 (by decide) (by decide) (by decide)
  have hh := root_Hsum q hq
  simp only [pow_one] at h1 hh
  rw [h1,h2,h3]
  linear_combination root_const+hh

private def Jw (q z : ℂ) : ℂ := z*D181 q z

private lemma Jw_eq (q z : ℂ) :
    Jw q z = ∑' n : ℕ, ((n+1:ℕ):ℂ)*z^(n+1)/(1-q^(n+1)) := by
  unfold Jw D181
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_succ]
  ring

private lemma Jw_summable (q z : ℂ) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℂ)*z^(n+1)/(1-q^(n+1))) :=
  ((Dsummable181 q z hq hz).mul_left z).congr (fun n => by rw [pow_succ]; ring)

private lemma root_D (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (j k : ℕ) (hj : 0 < j) (hj7 : j < 7) (hjk : j+k=7) :
    w^j*deriv (L q) (w^j) = w^j/(1-w^j)^2+
      Jw q (q*w^j)+Jw q (q*w^k) := by
  rw [(L_deriv q (w^j) hq hq0 (root_reg q hq j hj hj7)).deriv]
  have he := root_quot q j k hjk
  rw [he]
  unfold Jw
  have hz := pow_ne_zero j w0
  have hh : w^j*(q/(w^j)^2)=q*w^k := by
    calc
      _ = q/(w^j) := by field_simp [hz] <;> ring
      _ = _ := he
  calc
    _ = w^j/(1-w^j)^2+(q*w^j)*D181 q (q*w^j)+
      (w^j*(q/(w^j)^2))*D181 q (q*w^k) := by ring
    _ = _ := by rw [hh]

private lemma rootSum (n : ℕ) :
    w^n+w^(6*n)+w^(2*n)+w^(5*n)+w^(3*n)+w^(4*n)-6 =
      -7*(principal7 n:ℂ) := by
  rw [wpowmod n,wpowmod (6*n),wpowmod (2*n),wpowmod (5*n),wpowmod (3*n),wpowmod (4*n)]
  have hm := Nat.mod_lt n (by decide : 0<7)
  interval_cases h : n%7
  · have h6 : (6*n)%7=0 := by omega
    have h2 : (2*n)%7=0 := by omega
    have h5 : (5*n)%7=0 := by omega
    have h3 : (3*n)%7=0 := by omega
    have h4 : (4*n)%7=0 := by omega
    norm_num [h,h6,h2,h5,h3,h4,principal7]
  · have h6 : (6*n)%7=6 := by omega
    have h2 : (2*n)%7=2 := by omega
    have h5 : (5*n)%7=5 := by omega
    have h3 : (3*n)%7=3 := by omega
    have h4 : (4*n)%7=4 := by omega
    norm_num [h,h6,h2,h5,h3,h4,principal7] <;> linear_combination wcycl
  · have h6 : (6*n)%7=5 := by omega
    have h2 : (2*n)%7=4 := by omega
    have h5 : (5*n)%7=3 := by omega
    have h3 : (3*n)%7=6 := by omega
    have h4 : (4*n)%7=1 := by omega
    norm_num [h,h6,h2,h5,h3,h4,principal7] <;> linear_combination wcycl
  · have h6 : (6*n)%7=4 := by omega
    have h2 : (2*n)%7=6 := by omega
    have h5 : (5*n)%7=1 := by omega
    have h3 : (3*n)%7=2 := by omega
    have h4 : (4*n)%7=5 := by omega
    norm_num [h,h6,h2,h5,h3,h4,principal7] <;> linear_combination wcycl
  · have h6 : (6*n)%7=3 := by omega
    have h2 : (2*n)%7=1 := by omega
    have h5 : (5*n)%7=6 := by omega
    have h3 : (3*n)%7=5 := by omega
    have h4 : (4*n)%7=2 := by omega
    norm_num [h,h6,h2,h5,h3,h4,principal7] <;> linear_combination wcycl
  · have h6 : (6*n)%7=2 := by omega
    have h2 : (2*n)%7=3 := by omega
    have h5 : (5*n)%7=4 := by omega
    have h3 : (3*n)%7=1 := by omega
    have h4 : (4*n)%7=6 := by omega
    norm_num [h,h6,h2,h5,h3,h4,principal7] <;> linear_combination wcycl
  · have h6 : (6*n)%7=1 := by omega
    have h2 : (2*n)%7=5 := by omega
    have h5 : (5*n)%7=2 := by omega
    have h3 : (3*n)%7=4 := by omega
    have h4 : (4*n)%7=3 := by omega
    norm_num [h,h6,h2,h5,h3,h4,principal7] <;> linear_combination wcycl


private lemma weighted_root_sum (q : ℂ) (hq : ‖q‖ < 1) :
    Jw q (q*w^1)+Jw q (q*w^6)+Jw q (q*w^2)+Jw q (q*w^5)+
      Jw q (q*w^3)+Jw q (q*w^4)-6*Jw q q = -7*W q := by
  let f (j n : ℕ) : ℂ := ((n+1:ℕ):ℂ)*(q*w^j)^(n+1)/(1-q^(n+1))
  let g (n : ℕ) : ℂ := ((n+1:ℕ):ℂ)*q^(n+1)/(1-q^(n+1))
  have hs (j : ℕ) : Summable (f j) := Jw_summable q _ hq (root_norm q hq j)
  have hg : Summable g := Jw_summable q q hq hq
  have hh := (((((hs 1).hasSum.add (hs 6).hasSum).add (hs 2).hasSum).add
    (hs 5).hasSum).add (hs 3).hasSum).add (hs 4).hasSum
  have hh' := hh.sub (hg.hasSum.mul_left 6)
  have hterm (n : ℕ) :
      f 1 n+f 6 n+f 2 n+f 5 n+f 3 n+f 4 n-6*g n =
        -7*((principal7 (n+1):ℂ)*((n+1:ℕ):ℂ)*q^(n+1)/(1-q^(n+1))) := by
    dsimp only [f,g]
    simp only [mul_pow,← pow_mul]
    linear_combination (((n+1:ℕ):ℂ)*q^(n+1)/(1-q^(n+1)))*rootSum (n+1)
  have hsum := hh'.congr_fun (fun n => (hterm n).symm)
  have he := hsum.tsum_eq
  rw [tsum_mul_left] at he
  change (-7 * W q) =
    (∑' n : ℕ, f 1 n)+(∑' n : ℕ, f 6 n)+(∑' n : ℕ, f 2 n)+
      (∑' n : ℕ, f 5 n)+(∑' n : ℕ, f 3 n)+(∑' n : ℕ, f 4 n)-
      6*(∑' n : ℕ, g n) at he
  change _ = _
  simpa only [f,g,← Jw_eq] using he.symm

private lemma root_deriv_sum (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    w*deriv (L q) w+w^2*deriv (L q) (w^2)+w^3*deriv (L q) (w^3) =
      -2+6*(q*D181 q q)-7*W q := by
  have h1 := root_D q hq hq0 1 6 (by decide) (by decide) (by decide)
  have h2 := root_D q hq hq0 2 5 (by decide) (by decide) (by decide)
  have h3 := root_D q hq hq0 3 4 (by decide) (by decide) (by decide)
  have hh := weighted_root_sum q hq
  simp only [pow_one] at h1 hh
  rw [h1,h2,h3]
  change _ = -2+6*Jw q q-7*W q
  linear_combination root_dconst+hh


/-! ## Parity dissection of the actual theta lattice -/

private def evenTerm (q : ℂ) (n : ℤ) : ℂ := q^(n^2)
private def oddTerm (q : ℂ) (n : ℤ) : ℂ := q^(n*(n+1))

private lemma even_eq (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm q q n = evenTerm q n := by
  unfold ramanujanThetaTerm evenTerm
  rw [← pow_add, ← zpow_natCast, Nat.cast_add,
    thetaForwardExponent_cast, thetaBackwardExponent_cast]
  congr 1
  nlinarith only [two_mul_thetaForwardInteger n,two_mul_thetaBackwardInteger n]

private lemma odd_eq (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm (q^2) 1 n = oddTerm q n := by
  unfold ramanujanThetaTerm oddTerm
  rw [one_pow,mul_one,← pow_mul,← zpow_natCast,Nat.cast_mul,
    thetaForwardExponent_cast]
  change q^((2:ℤ)*thetaForwardInteger n) = q^(n*(n+1))
  rw [two_mul_thetaForwardInteger]

private lemma even_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (evenTerm q) := by
  have hd : ‖q*q‖ < 1 := by
    rw [← pow_two]
    exact diskPow q hq 2 (by decide)
  have hs := thetaSummable_of_norm_mul_lt_one q q hd
  change Summable (ramanujanThetaTerm q q) at hs
  exact hs.congr (even_eq q)

private lemma odd_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (oddTerm q) := by
  have hd : ‖q^2*(1:ℂ)‖ < 1 := by
    rw [mul_one]
    exact diskPow q hq 2 (by decide)
  have hs := thetaSummable_of_norm_mul_lt_one (q^2) 1 hd
  change Summable (ramanujanThetaTerm (q^2) 1) at hs
  exact hs.congr (odd_eq q)

private lemma odd_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℤ, oddTerm q n) = 2*psi (q^2) := by
  have hs := odd_summable q hq
  have hp : Summable (fun n : ℕ => oddTerm q (n:ℤ)) :=
    hs.comp_injective (by intro i j hij; change (i:ℤ)=(j:ℤ) at hij; omega)
  have hn : Summable (fun n : ℕ => oddTerm q (-((n:ℤ)+1))) :=
    hs.comp_injective (by
      intro i j hij
      change -((i:ℤ)+1) = -((j:ℤ)+1) at hij
      omega)
  have hneg (n : ℕ) : oddTerm q (-((n:ℤ)+1)) = oddTerm q (n:ℤ) := by
    unfold oddTerm
    congr 1
    ring
  have hnat (n : ℕ) : oddTerm q (n:ℤ) = (q^2)^(n*(n+1)/2) := by
    rw [← odd_eq,ramanujanThetaTerm,one_pow,mul_one,thetaForwardExponent_natCast]
  rw [tsum_of_nat_of_neg_add_one hp hn]
  simp_rw [hneg,hnat]
  unfold psi
  ring

private lemma pair_summable {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    Summable (fun p : ι × κ => f p.1*g p.2) := by
  have hm := hf.norm.mul_of_nonneg hg.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact hm.of_norm_bounded (fun p => by rw [norm_mul])

private lemma pair_tsum {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
    (hf : Summable f) (hg : Summable g) :
    (∑' p : ι × κ, f p.1*g p.2) = (∑' i, f i)*(∑' j, g j) := by
  calc
    _ = ∑' i : ι, ∑' j : κ, f i*g j := (pair_summable hf hg).tsum_prod
    _ = ∑' i : ι, f i*(∑' j, g j) := by
      apply tsum_congr
      intro i
      rw [tsum_mul_left]
    _ = _ := by rw [tsum_mul_right]

private def parityResidue (y : ℤ) : Fin 2 :=
  ⟨Int.toNat (y%2), by
    have h0 : 0 ≤ y%2 := Int.emod_nonneg _ (by norm_num)
    have h2 : y%2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    omega⟩

private def thetaParity : (Fin 2 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.2.1-p.2.2,2*p.2.2+(p.1.val:ℤ))
  invFun p := (parityResidue p.2,p.1+p.2/2,p.2/2)
  left_inv p := by
    rcases p with ⟨r,a,b⟩
    have hr0 : 0 ≤ (r.val:ℤ) := by positivity
    have hr2 : (r.val:ℤ) < 2 := by exact_mod_cast r.isLt
    have hm : (2*b+(r.val:ℤ))%2 = (r.val:ℤ) := by omega
    have hd : (2*b+(r.val:ℤ))/2 = b := by omega
    apply Prod.ext
    · apply Fin.ext
      change Int.toNat ((2*b+(r.val:ℤ))%2) = r.val
      rw [hm]
      simp
    · change (a-b+(2*b+(r.val:ℤ))/2,(2*b+(r.val:ℤ))/2) = (a,b)
      rw [hd]
      congr 1 <;> ring
  right_inv p := by
    rcases p with ⟨x,y⟩
    have h0 : 0 ≤ y%2 := Int.emod_nonneg _ (by norm_num)
    have hc := Int.toNat_of_nonneg h0
    change (x+y/2-y/2,2*(y/2)+(Int.toNat (y%2):ℤ)) = (x,y)
    rw [hc]
    apply Prod.ext <;> omega

private def quadTerm (q : ℂ) (p : ℤ × ℤ) : ℂ :=
  q^(p.1^2+p.1*p.2+2*p.2^2)

private lemma row_even (q : ℂ) (hq0 : q ≠ 0) (a b : ℤ) :
    quadTerm q (thetaParity (0,a,b)) = evenTerm q a*evenTerm (q^7) b := by
  change q^((a-b)^2+(a-b)*(2*b+0)+2*(2*b+0)^2) = q^(a^2)*(q^(7:ℕ))^(b^2)
  have h7 : q^(7:ℕ) = q^(7:ℤ) := (zpow_natCast q 7).symm
  rw [h7,← zpow_mul,← zpow_add₀ hq0]
  congr 1
  ring

private lemma row_odd (q : ℂ) (hq0 : q ≠ 0) (a b : ℤ) :
    quadTerm q (thetaParity (1,a,b)) =
      q^2*(oddTerm q a*oddTerm (q^7) b) := by
  change q^((a-b)^2+(a-b)*(2*b+1)+2*(2*b+1)^2) =
    q^(2:ℕ)*(q^(a*(a+1))*(q^(7:ℕ))^(b*(b+1)))
  have h2 : q^(2:ℕ) = q^(2:ℤ) := (zpow_natCast q 2).symm
  have h7 : q^(7:ℕ) = q^(7:ℤ) := (zpow_natCast q 7).symm
  rw [h2,h7,← zpow_mul,← zpow_add₀ hq0,← zpow_add₀ hq0]
  congr 1
  ring

private lemma theta_dissection (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaT q = phi q*phi (q^7)+4*(q^2*psi (q^2)*psi (q^14)) := by
  have h7 := diskPow q hq 7 (by decide)
  let f : ℤ × ℤ → ℂ := quadTerm q
  have he : Summable (fun p : ℤ × ℤ => f (thetaParity (0,p))) :=
    (pair_summable (even_summable q hq) (even_summable (q^7) h7)).congr
      (fun p => (row_even q hq0 p.1 p.2).symm)
  have ho : Summable (fun p : ℤ × ℤ => f (thetaParity (1,p))) :=
    ((pair_summable (odd_summable q hq) (odd_summable (q^7) h7)).mul_left
      (q^2)).congr (fun p => (row_odd q hq0 p.1 p.2).symm)
  have hs : Summable (fun p : Fin 2 × ℤ × ℤ => f (thetaParity p)) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    constructor
    · intro i
      fin_cases i
      · exact he.norm
      · exact ho.norm
    · exact Summable.of_finite
  have h0 : (∑' p : ℤ × ℤ, f (thetaParity (0,p))) = phi q*phi (q^7) := by
    calc
      _ = ∑' p : ℤ × ℤ, evenTerm q p.1*evenTerm (q^7) p.2 :=
        tsum_congr (fun p => row_even q hq0 p.1 p.2)
      _ = _ := pair_tsum (even_summable q hq) (even_summable (q^7) h7)
  have h1 : (∑' p : ℤ × ℤ, f (thetaParity (1,p))) =
      4*(q^2*psi (q^2)*psi (q^14)) := by
    calc
      _ = ∑' p : ℤ × ℤ, q^2*(oddTerm q p.1*oddTerm (q^7) p.2) :=
        tsum_congr (fun p => row_odd q hq0 p.1 p.2)
      _ = q^2*((∑' a : ℤ, oddTerm q a)*(∑' b : ℤ, oddTerm (q^7) b)) := by
        rw [tsum_mul_left,pair_tsum (odd_summable q hq) (odd_summable (q^7) h7)]
      _ = _ := by
        rw [odd_tsum q hq,odd_tsum (q^7) h7,show (q^7)^2=q^14 by ring]
        ring
  calc
    thetaT q = ∑' p : ℤ × ℤ, f p := rfl
    _ = ∑' p : Fin 2 × ℤ × ℤ, f (thetaParity p) := (thetaParity.tsum_eq f).symm
    _ = ∑' i : Fin 2, ∑' p : ℤ × ℤ, f (thetaParity (i,p)) := hs.tsum_prod
    _ = _ := by rw [tsum_fintype,Fin.sum_univ_two,h0,h1]

/-! Compare the unsigned Lambert sum to the two preceding proved entries.
No import of the unfinished Entry 18.2.14 is used. -/

private def lambert (q : ℂ) (n : ℕ) : ℂ :=
  (chi7 (n+1):ℂ)*q^(n+1)/(1-q^(n+1))

private def signedLambert (q : ℂ) (n : ℕ) : ℂ :=
  (chi7 (n+1):ℂ)*q^(n+1)/(1-(-q)^(n+1))

private def correction (q : ℂ) (n : ℕ) : ℂ :=
  if n%2=0 then lambert (q^2) n else 0

private lemma chi_norm (n : ℕ) : ‖(chi7 n : ℂ)‖ ≤ 1 := by
  unfold chi7
  split_ifs <;> norm_num

private lemma lambert_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (lambert q) := by
  have hs := Hsummable q q hq hq
  apply hs.norm.of_norm_bounded
  intro n
  rw [lambert,mul_div_assoc,norm_mul]
  calc
    _ ≤ 1*‖q^(n+1)/(1-q^(n+1))‖ :=
      mul_le_mul_of_nonneg_right (chi_norm (n+1)) (norm_nonneg _)
    _ = _ := one_mul _

private lemma correction_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (correction q) := by
  have hs := lambert_summable (q^2) (diskPow q hq 2 (by decide))
  apply hs.norm.of_norm_bounded
  intro n
  unfold correction
  split_ifs <;> simp

private lemma scalar_identity (z : ℂ) (h1 : 1-z ≠ 0) (h2 : 1-z^2 ≠ 0) :
    z/(1-z)-2*(z^2/(1-z^2)) = z/(1+z) := by
  have hp : 1+z ≠ 0 := by
    intro h
    apply h2
    linear_combination (1-z)*h
  field_simp [h1,h2,hp] <;> ring

private lemma lambert_term (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    lambert q n-2*correction q n = signedLambert q n := by
  by_cases he : n%2=0
  · have hodd : Odd (n+1) := ⟨n/2, by omega⟩
    have hsign : (-q)^(n+1) = -(q^(n+1)) := hodd.neg_pow q
    have hp : (q^2)^(n+1) = (q^(n+1))^2 := by
      rw [← pow_mul,Nat.mul_comm 2 (n+1),pow_mul]
    have h1 := den_ne181 q hq n
    have h2 : 1-(q^(n+1))^2 ≠ 0 := by
      rw [← hp]
      exact den_ne181 (q^2) (diskPow q hq 2 (by decide)) n
    have h := scalar_identity (q^(n+1)) h1 h2
    simp only [correction,if_pos he,lambert,signedLambert,hsign,sub_neg_eq_add,hp,
      mul_div_assoc]
    linear_combination (chi7 (n+1):ℂ)*h
  · have heven : Even (n+1) := ⟨(n+1)/2, by omega⟩
    have hsign : (-q)^(n+1) = q^(n+1) := heven.neg_pow q
    simp [correction,he,lambert,signedLambert,hsign]

private lemma correction_tsum (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, correction q n) =
      ∑' n : ℕ, (chi7 (2*n+1):ℂ)*(q^2)^(2*n+1)/(1-(q^2)^(2*n+1)) := by
  have hs := correction_summable q hq
  have he : Summable (fun n : ℕ => correction q (2*n)) :=
    hs.comp_injective (by intro i j hij; change 2*i=2*j at hij; omega)
  have ho : Summable (fun n : ℕ => correction q (2*n+1)) :=
    hs.comp_injective (by intro i j hij; change 2*i+1=2*j+1 at hij; omega)
  have heq : (∑' n : ℕ, correction q (2*n)) =
      ∑' n : ℕ, (chi7 (2*n+1):ℂ)*(q^2)^(2*n+1)/(1-(q^2)^(2*n+1)) := by
    apply tsum_congr
    intro n
    simp only [correction,if_pos (show (2*n)%2=0 by omega),lambert]
  have hoq : (∑' n : ℕ, correction q (2*n+1)) = 0 := by
    calc
      _ = ∑' _ : ℕ, (0:ℂ) := by
        apply tsum_congr
        intro n
        simp only [correction,if_neg (show (2*n+1)%2 ≠ 0 by omega)]
      _ = _ := tsum_zero
  have h := tsum_even_add_odd he ho
  rw [heq,hoq,add_zero] at h
  exact h.symm

private lemma lambert_identity (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, signedLambert q n) = S q-2*(∑' n : ℕ, correction q n) := by
  calc
    _ = ∑' n : ℕ, (lambert q n-2*correction q n) :=
      tsum_congr (fun n => (lambert_term q hq n).symm)
    _ = _ := by
      change _ = (∑' n : ℕ, lambert q n)-2*(∑' n : ℕ, correction q n)
      rw [(lambert_summable q hq).tsum_sub ((correction_summable q hq).mul_left 2),
        tsum_mul_left]

private lemma theta_lambert (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaT q = 1+2*S q := by
  have h12 := RNotes.PartI.Chapter18.Entry_18_2_12.entry_18_2_12 q hq
  change phi q*phi (q^7) = 1+2*(∑' n : ℕ, signedLambert q n) at h12
  have h13 := RNotes.PartI.Chapter18.Entry_18_2_13.entry_18_2_13 (q^2)
    (diskPow q hq 2 (by decide))
  change q^2*psi (q^2)*psi ((q^2)^7) =
    ∑' n : ℕ, (chi7 (2*n+1):ℂ)*(q^2)^(2*n+1)/(1-(q^2)^(2*n+1)) at h13
  rw [show (q^2)^7=q^14 by ring] at h13
  have ht := theta_dissection q hq hq0
  rw [h12,h13,← correction_tsum q hq,lambert_identity q hq] at ht
  linear_combination ht

private lemma theta_zero : thetaT 0 = 1 := by
  unfold thetaT
  rw [tsum_eq_single ((0:ℤ),(0:ℤ))]
  · norm_num
  · intro p hp
    have hn : p.1^2+p.1*p.2+2*p.2^2 ≠ 0 := by
      intro hz
      have hy : p.2=0 := by
        by_contra hne
        have hpos : 0 < p.2^2 := sq_pos_of_ne_zero hne
        nlinarith only [hz,hpos,sq_nonneg (2*p.1+p.2)]
      have hx : p.1=0 := by
        by_contra hne
        have hpos : 0 < p.1^2 := sq_pos_of_ne_zero hne
        rw [hy] at hz
        nlinarith only [hz,hpos]
      exact hp (Prod.ext hx hy)
    simp [zero_zpow,hn]

end

/-- Entry 18.2.15: `entry15` holds for all parameters. -/
theorem entry_18_2_15 (q : ℂ) : RNotes.PartI.Chapter18.entry15 q := by
  unfold entry15
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q=0
  · subst q
    rw [theta_zero]
    simp [pow_succ]
  · have hx : Reg q w := by simpa only [pow_one] using root_reg q hq 1 (by decide) (by decide)
    have hy := root_reg q hq 2 (by decide) (by decide)
    have hxy : Reg q (w*w^2) := by
      rw [show w*w^2=w^3 by ring]
      exact root_reg q hq 3 (by decide) (by decide)
    have h := square_addition q w (w^2) hq hq0 hx hy hxy
    rw [show w*w^2=w^3 by ring,root_logsum q hq hq0,← theta_lambert q hq hq0,
      root_deriv_sum q hq hq0] at h
    have hg : (G/2*thetaT q)^2 = (-7/4)*thetaT q^2 := by
      rw [mul_pow,div_pow,Gsq]
      ring
    rw [hg] at h
    change thetaT q^2 = 1+4*W q
    linear_combination (-4/7:ℂ)*h

end RNotes.PartI.Chapter18.Entry_18_2_15


