-- Prove2me | Definitions.hex_26.hex_23.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAnalytic
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAnalytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:40:20.313663+00:00
-- url     : https://prove2.me/theorems/2623f1b5-fb60-5530-ae7e-0ec525581fde
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_ThetaAnalytic
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaAnalytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_ThetaAnalytic of the rnote repository at 10f18208.

import Definitions.hex_bf.hex_6a.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_S5Route
import Definitions.hex_15.hex_6f.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Watson
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Calculus.LogDeriv

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
UNCOMPILED / NOT RUN. Initial unconditional producers for the 212 duplication route.
rnote pin 2657a220d91f5bfef3503e8affaa4fea6beedab4;
Mathlib pin 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
This file does not claim the remaining gASD finite-part or addition theorem.
-/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

open Filter
open scoped Topology BigOperators
open RNotes.PartIII.Basic.QSeries

noncomputable def pochFinite212 (Q : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ n ∈ Finset.range N, (1 - z * Q ^ n)

theorem poch_multipliableLocallyUniformlyOn212 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    MultipliableLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) => 1 - z * Q ^ n) Set.univ := by
  use fun z => ∏' n : ℕ, (1 - z * Q ^ n)
  simp_rw [sub_eq_add_neg]
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K hK hcK
  by_cases hN : K.Nonempty
  · obtain ⟨z₀, hz₀, _, HB⟩ := hcK.exists_sSup_image_eq_and_ge hN
      (show ContinuousOn (fun z : ℂ => ‖z‖) K by fun_prop)
    have hs : Summable (fun n : ℕ => ‖z₀‖ * ‖Q‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left ‖z₀‖
    apply hs.hasProdUniformlyOn_nat_one_add hcK
    · filter_upwards with n z hz
      simpa only [norm_neg, norm_mul, norm_pow] using
        mul_le_mul_of_nonneg_right (HB z hz) (pow_nonneg (norm_nonneg Q) n)
    · intro n
      fun_prop
  · rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    simpa [Set.not_nonempty_iff_eq_empty.mp hN] using tendstoUniformlyOn_empty

theorem pochFinite_tendstoLocallyUniformlyOn212 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    TendstoLocallyUniformlyOn (pochFinite212 Q) (fun z => qPochhammerInf z Q)
      atTop Set.univ := by
  exact (poch_multipliableLocallyUniformlyOn212 Q hQ).hasProdLocallyUniformlyOn
    |>.tendstoLocallyUniformlyOn_finsetRange

theorem poch_differentiable212 (Q : ℂ) (hQ : ‖Q‖ < 1) :
    Differentiable ℂ (fun z => qPochhammerInf z Q) := by
  have hf (N : ℕ) : DifferentiableOn ℂ (pochFinite212 Q N) Set.univ := by
    unfold pochFinite212
    simpa only [Finset.prod_fn] using
      DifferentiableOn.finset_prod (fun (n : ℕ) (_ : n ∈ Finset.range N) =>
        (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => 1 - z * Q ^ n) Set.univ))
  exact differentiableOn_univ.mp <|
    (pochFinite_tendstoLocallyUniformlyOn212 Q hQ).differentiableOn
      (Filter.Eventually.of_forall hf) isOpen_univ

theorem poch_head212 (Q z : ℂ) (hQ : ‖Q‖ < 1) :
    qPochhammerInf z Q = (1 - z) * qPochhammerInf (Q * z) Q := by
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift z Q hQ 1
  first | exact h
        | (have hsimpa_aux := h; simp only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := h; simp only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta RNotes.Upstream.finiteQPoch_succ; simpa only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] using h)
        | (delta RNotes.Upstream.finiteQPoch_zero; simpa only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] using h)
        | (delta pow_zero; simpa only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] using h)
        | (delta pow_one; simpa only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] using h)
        | (delta mul_one; simpa only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] using h)
        | (delta one_mul; simpa only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] using h)
        | simpa only [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one, one_mul, mul_comm Q z] using h

noncomputable def thetaPair212 (Q z : ℂ) : ℂ :=
  qPochhammerInf z Q * qPochhammerInf (Q / z) Q

noncomputable def thetaLog212 (Q z : ℂ) : ℂ :=
  -z * logDeriv (thetaPair212 Q) z

theorem thetaPair_reflect212 (Q z : ℂ) (hQ0 : Q ≠ 0) (hz0 : z ≠ 0) :
    thetaPair212 Q (Q / z) = thetaPair212 Q z := by
  unfold thetaPair212
  have h : Q / (Q / z) = z := by field_simp
  rw [h, mul_comm]

theorem thetaPair_shift212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hz0 : z ≠ 0) :
    thetaPair212 Q (Q * z) = -(thetaPair212 Q z) / z := by
  unfold thetaPair212
  have h : Q / (Q * z) = 1 / z := by field_simp
  rw [h, poch_head212 Q (1 / z) hQ, poch_head212 Q z hQ]
  have h' : Q * (1 / z) = Q / z := by ring
  rw [h']
  field_simp
  ring

theorem thetaPair_differentiableAt212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz0 : z ≠ 0) :
    DifferentiableAt ℂ (thetaPair212 Q) z := by
  exact (poch_differentiable212 Q hQ z).mul
    ((poch_differentiable212 Q hQ (Q / z)).comp z
      ((differentiableAt_const Q).div differentiableAt_id hz0))

theorem thetaPair_ne_zero212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ∀ m : ℤ, z ≠ Q ^ m) : thetaPair212 Q z ≠ 0 := by
  exact mul_ne_zero (Watson.qPoch_zeta_ne_zero Q z hQ hQ0 hz0 hz)
    (Watson.qPoch_q_div_zeta_ne_zero Q z hQ hQ0 hz0 hz)

theorem thetaLog_reflect212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) : thetaLog212 Q (Q / z) = -thetaLog212 Q z := by
  have he : (fun w : ℂ => thetaPair212 Q (Q / w)) =ᶠ[𝓝 z] thetaPair212 Q := by
    filter_upwards [show {0}ᶜ ∈ 𝓝 z from isOpen_compl_singleton.mem_nhds hz0] with w hw
    exact thetaPair_reflect212 Q w hQ0 hw
  have hld : logDeriv (fun w : ℂ => thetaPair212 Q (Q / w)) z =
      logDeriv (thetaPair212 Q) z := by
    rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, thetaPair_reflect212 Q z hQ0 hz0]
  have hg : HasDerivAt (fun w : ℂ => Q / w) (Q * -(z ^ 2)⁻¹) z := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hz0).const_mul Q
  have hc := logDeriv_comp
    (thetaPair_differentiableAt212 Q (Q / z) hQ (div_ne_zero hQ0 hz0)) hg.differentiableAt
  change logDeriv (fun w : ℂ => thetaPair212 Q (Q / w)) z =
    logDeriv (thetaPair212 Q) (Q / z) * deriv (fun w : ℂ => Q / w) z at hc
  rw [hld, hg.deriv] at hc
  unfold thetaLog212
  field_simp [hz0] at hc ⊢
  linear_combination -hc

theorem thetaLog_shift212 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz0 : z ≠ 0) (hz : ∀ m : ℤ, z ≠ Q ^ m) :
    thetaLog212 Q (Q * z) = thetaLog212 Q z + 1 := by
  have hB := thetaPair_ne_zero212 Q z hQ hQ0 hz0 hz
  have hdB := thetaPair_differentiableAt212 Q z hQ hz0
  have he : (fun w : ℂ => thetaPair212 Q (Q * w)) =ᶠ[𝓝 z]
      (fun w : ℂ => -(thetaPair212 Q w) / w) := by
    filter_upwards [show {0}ᶜ ∈ 𝓝 z from isOpen_compl_singleton.mem_nhds hz0] with w hw
    exact thetaPair_shift212 Q w hQ hQ0 hw
  have hld : logDeriv (fun w : ℂ => thetaPair212 Q (Q * w)) z =
      logDeriv (fun w : ℂ => -(thetaPair212 Q w) / w) z := by
    rw [logDeriv_apply, logDeriv_apply, he.deriv_eq, thetaPair_shift212 Q z hQ hQ0 hz0]
  have hg : HasDerivAt (fun w : ℂ => Q * w) Q z := by
    first | exact (hasDerivAt_id z).const_mul Q | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id z).const_mul Q; simp only [mul_one] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_one; simpa only [mul_one] using (hasDerivAt_id z).const_mul Q) | simpa only [mul_one] using (hasDerivAt_id z).const_mul Q
  have hc := logDeriv_comp
    (thetaPair_differentiableAt212 Q (Q * z) hQ (mul_ne_zero hQ0 hz0)) hg.differentiableAt
  change logDeriv (fun w : ℂ => thetaPair212 Q (Q * w)) z =
    logDeriv (thetaPair212 Q) (Q * z) * deriv (fun w : ℂ => Q * w) z at hc
  rw [hld, hg.deriv] at hc
  have hdiv := logDeriv_div (f := fun w : ℂ => -(thetaPair212 Q w)) (g := fun w : ℂ => w) z
    (neg_ne_zero.mpr hB) hz0 hdB.neg differentiableAt_id
  beta_reduce at hdiv
  have hneg : logDeriv (fun w : ℂ => -(thetaPair212 Q w)) z =
      logDeriv (thetaPair212 Q) z := by
    simpa only [neg_one_mul] using
      (logDeriv_const_mul (f := thetaPair212 Q) z (-1) (by norm_num))
  rw [hneg, logDeriv_id'] at hdiv
  rw [hdiv] at hc
  unfold thetaLog212
  field_simp [hz0] at hc ⊢
  linear_combination hc

end RNotes.PartIII.Chapter02.Entry_2_1_2.GDup


