-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.pbOp_gamma
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:12:38.387795+00:00
-- url     : https://prove2.me/submissions/cb24c11d-11dd-4c6b-a712-8b6aec7c74d7

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

namespace Aux
theorem dnorm {z : ℂ} (hz : z ≠ 0) (n : ℕ) : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w : ℂ => ((‖w‖ ^ n : ℝ) : ℂ)) L z ∧
    ∀ v, L v = (((n : ℝ) * ‖z‖ ^ n * (z.re * v.re + z.im * v.im) / ‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have h1 : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im)
      ((z.re • Complex.reCLM + z.re • Complex.reCLM) + (z.im • Complex.imCLM + z.im • Complex.imCLM)) z :=
    ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt)).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
  have e2 : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hne : z.re * z.re + z.im * z.im ≠ 0 := by rw [e2]; exact pow_ne_zero _ hn
  have h2 := h1.sqrt hne
  have e : (fun w : ℂ => Real.sqrt (w.re * w.re + w.im * w.im)) = fun w => ‖w‖ := by
    funext w; rw [← Complex.normSq_apply]; rfl
  rw [e, e2, Real.sqrt_sq (norm_nonneg z)] at h2
  have h3 := h2.pow n
  have h4 := Complex.ofRealCLM.hasFDerivAt.comp z h3
  refine ⟨_, h4, fun v => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, nsmul_eq_mul]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    field_simp
    ring

theorem wg {r : ℕ} (l : Fin r) {c : Fin r → ℂ} (hc : c l ≠ 0) (n : ℕ) :
    ∃ L : (Fin r → ℂ) →L[ℝ] ℂ, fderiv ℝ (fun x : Fin r → ℂ => ((‖x l‖ ^ n : ℝ) : ℂ)) c = L ∧
      ∀ v, L v = (((n : ℝ) * ‖c l‖ ^ n * ((c l).re * (v l).re + (c l).im * (v l).im) / ‖c l‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨L, hL, hv⟩ := dnorm hc n
  have hp : HasFDerivAt (fun x : Fin r → ℂ => x l) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℂ) l) c :=
    hasFDerivAt_apply l c
  have := hL.comp c hp
  exact ⟨_, this.fderiv, fun v => hv (v l)⟩
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
theorem _root_.solution (l : Fin r) {c : Fin r → ℂ} (hc : c ∈ OmX r) : ∀ n : ℕ,
    pbOp l (fun x : Fin r → ℂ => ((‖x l‖ ^ n : ℝ) : ℂ)) c = ((n : ℂ) / 2) * ((‖c l‖ ^ n : ℝ) : ℂ)
   := by
  intro n
  have hl : c l ≠ 0 := hc l
  obtain ⟨L, hf, hv⟩ := Aux.wg l hl n
  unfold pbOp
  rw [if_pos hc]
  unfold wirtBar
  rw [hf, hv, hv]
  have hn : (‖c l‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hl)
  have hsq : ((c l).re : ℂ) * (c l).re + ((c l).im : ℂ) * (c l).im = (‖c l‖ : ℂ) ^ 2 := by
    have : (c l).re * (c l).re + (c l).im * (c l).im = ‖c l‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact_mod_cast this
  have hz : c l = ((c l).re : ℂ) + ((c l).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  have hzb : star (c l) = ((c l).re : ℂ) - ((c l).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp only [Pi.single_eq_same, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, zero_add, smul_eq_mul]
  beta_reduce
  generalize (c l).re = a at *
  generalize (c l).im = b at *
  generalize ‖c l‖ = N at *
  push_cast
  rw [hzb]
  field_simp
  linear_combination (n : ℂ) * hsq - ((n : ℂ) * (b : ℂ) ^ 2) * Complex.I_sq

