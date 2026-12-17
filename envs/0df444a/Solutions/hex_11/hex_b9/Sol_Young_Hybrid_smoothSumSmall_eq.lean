-- Prove2me | solution 1 for Young.Hybrid.smoothSumSmall_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:06:56.018129+00:00
-- url     : https://prove2.me/submissions/7f88d71f-383f-4dfa-bf3a-e534bca9018c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_1d.hex_21.Thm_Young_Hybrid_integrable_wHat_integrand
import Theorems.hex_74.hex_b5.Thm_Young_Hybrid_smoothGP_small_eq
import Mathlib

/-!
# `S_{≤Y}` expanded (blueprint, Prop. 5.3)

`smoothGP_small_eq`: the integrand of `S_{≤Y}` as a sum over moduli `q`, primitive `χ*` mod
`q'* ∣ q'` with `q'* r_k ≤ Y`, and pairs `x, y`:
`Σ_q Σ_{χ*} Σ_{x,y} w(q/Q) (qk/φ(q')) 1[orth mod r_k k] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁) \bar χ(y₂)} · w(|t|/T) e^{it log(x₁y₂/(y₁x₂))}`,
where `χ` is `χ*` lifted to level `q'`. The weight `qk/φ(qk)` and the `θ`-orthogonality factor
`φ(r_k k)` combine to `qk/φ(q')`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid













end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **`S_{≤Y}` after the `t`-integral**: each term carries `W_T(log(x₁y₂/(y₁x₂)))`. -/
theorem solution (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α : ℝ) : ℂ) =
      ∑ q ∈ moduliW Q, ∑ x ∈ primSigma (kCompl q k), ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) *
          wHat w T (logRatio u v) := by
  unfold smoothSumP
  rw [← integral_complex_ofReal]
  simp_rw [smoothGP_small_eq w hk α]
  have hI : ∀ (c : ℂ) (u v : ℕ × ℕ), MeasureTheory.Integrable fun t : ℝ ↦
      c * ((w.w (|t| / T) : ℂ) * Complex.exp ((t * logRatio u v : ℝ) * Complex.I)) :=
    fun c u v ↦ (integrable_wHat_integrand w hT _).const_mul c
  rw [MeasureTheory.integral_finsetSum _ fun q _ ↦ MeasureTheory.integrable_finsetSum _ fun x _ ↦
    MeasureTheory.integrable_finsetSum _ fun u _ ↦ MeasureTheory.integrable_finsetSum _ fun v _ ↦
      hI _ u v]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun x _ ↦ MeasureTheory.integrable_finsetSum _ fun u _ ↦
    MeasureTheory.integrable_finsetSum _ fun v _ ↦ hI _ u v]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun u _ ↦ MeasureTheory.integrable_finsetSum _ fun v _ ↦
    hI _ u v]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun v _ ↦ hI _ u v]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, wHat]
