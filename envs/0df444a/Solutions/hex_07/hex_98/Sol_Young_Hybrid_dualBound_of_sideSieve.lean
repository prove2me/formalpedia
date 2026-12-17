-- Prove2me | solution 1 for Young.Hybrid.dualBound_of_sideSieve
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:00:43.847871+00:00
-- url     : https://prove2.me/submissions/9fb4e26b-abb4-4af2-9285-8b181e719721

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_98.hex_e3.Def_Young_Hybrid_DualLimit
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_b0.hex_fa.Def_Young_Hybrid_SideYoung
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_69.hex_62.Thm_Young_Hybrid_bnrm_sq
import Theorems.hex_50.hex_fe.Thm_Young_Hybrid_fam_eq_sum_famSet
import Theorems.hex_c3.hex_02.Thm_Young_Hybrid_tendsto_integral_cutoff
import Mathlib

/-!
# From compactly supported coefficients to the dual bound (Theorem 1.5, stage E2)

`DualBound` asks for `Σ_x |Σ ∫_{dyadic T} β Λ|² ≤ D Σ ∫_{dyadic T} |β|²` for continuous `β`, while
the bilinear calculus works with continuous, compactly supported `β` (`SideSieve`).
`dualBound_of_sideSieve`: a side sieve on `dyadic T` gives the dual bound.
The proof multiplies `β` by continuous cutoffs `h_n`, supported in `dyadic T`, with
`h_n → 1_{dyadic T}` away from the four boundary points, and uses dominated convergence.
-/

open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace Young.Hybrid



theorem continuous_cutoff (T : ℝ) (n : ℕ) : Continuous (cutoff T n) := by
  unfold cutoff
  have ha : Continuous fun t : ℝ ↦ |t| := continuous_abs
  exact continuous_const.max (continuous_const.min
    ((continuous_const.mul (ha.sub continuous_const)).min
      (continuous_const.mul (continuous_const.sub ha))))

theorem cutoff_nonneg (T : ℝ) (n : ℕ) (t : ℝ) : 0 ≤ cutoff T n t := le_max_left _ _



theorem cutoff_eq_zero {T : ℝ} (n : ℕ) {t : ℝ} (ht : t ∉ dyadic T) : cutoff T n t = 0 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  unfold cutoff
  refine max_eq_left ((min_le_right _ _).trans ?_)
  simp only [dyadic, Set.mem_setOf_eq, not_and_or, not_le] at ht
  rcases ht with h | h
  · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))
  · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hn.le (by linarith))









variable {k : ℕ}



end Young.Hybrid



open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {k : ℕ}

/-- **The dual bound from a side sieve on `dyadic T`.** -/
theorem solution {Qs : Finset ℕ} {T N : ℝ} {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) {D : ℝ}
    (h : SideSieve (famSet Qs k) (dyadic T) (fun x t p ↦ Λ x.1 x.2.1 x.2.2 t p) (pairs N) D) :
    DualBound Qs k T N Λ D := by
  intro β hβ
  set β' : (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℂ :=
    fun x t ↦ β x.1 x.2.1 x.2.2 t
  set Λ' : (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℕ × ℕ → ℂ :=
    fun x t p ↦ Λ x.1 x.2.1 x.2.2 t p
  set βn : ℕ → (Σ q : ℕ, DirichletCharacter ℂ q × DirichletCharacter ℂ k) → ℝ → ℂ :=
    fun n x t ↦ β' x t * (cutoff T n t : ℂ)
  have hadm : ∀ n, BetaIn (dyadic T) (βn n) := by
    intro n
    refine ⟨fun x ↦ ⟨(hβ _ _ _).mul (Complex.continuous_ofReal.comp (continuous_cutoff T n)), ?_⟩,
      fun x t ht ↦ ?_⟩
    · refine HasCompactSupport.intro (isCompact_Icc (a := -|T|) (b := |T|)) fun t ht ↦ ?_
      simp only [βn]
      rw [cutoff_eq_zero n fun h' ↦ ht (abs_le.1 (h'.2.trans (le_abs_self T))),
        Complex.ofReal_zero, mul_zero]
    · simp only [βn]
      rw [cutoff_eq_zero n ht, Complex.ofReal_zero, mul_zero]
  have hlim1 : ∀ p, Tendsto (fun n ↦ sideSum (famSet Qs k) (βn n) Λ' p) atTop
      (𝓝 (dualVec Qs k T Λ β p)) := by
    intro p
    unfold sideSum dualVec
    rw [fam_eq_sum_famSet]
    refine tendsto_finsetSum _ fun x _ ↦ ?_
    have := tendsto_integral_cutoff T ((hβ x.1 x.2.1 x.2.2).mul (hΛ x.1 x.2.1 x.2.2 p)) one_ne_zero
    refine this.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [βn, β', Λ', Pi.mul_apply]; ring
  have hlim2 : Tendsto (fun n ↦ bnrm (famSet Qs k) (βn n) ^ 2) atTop
      (𝓝 (betaNormSq Qs k T β)) := by
    simp only [bnrm_sq]
    unfold betaNormSq
    rw [fam_eq_sum_famSet]
    refine tendsto_finsetSum _ fun x _ ↦ ?_
    have hc : Continuous fun t ↦ ((‖β' x t‖ ^ 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((hβ x.1 x.2.1 x.2.2).norm.pow 2)
    have h1 := tendsto_integral_cutoff T hc two_ne_zero
    have e : ∀ n, (∫ t, ((‖β' x t‖ ^ 2 : ℝ) : ℂ) * (cutoff T n t : ℂ) ^ 2) =
        ((∫ t, ‖βn n x t‖ ^ 2 : ℝ) : ℂ) := by
      intro n
      rw [← integral_complex_ofReal]
      congr 1; funext t
      simp only [βn, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (cutoff_nonneg _ _ _)]
      push_cast; ring
    simp only [e, integral_complex_ofReal] at h1
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    simpa only [Function.comp_def, Complex.ofReal_re] using h2
  have hlimL : Tendsto (fun n ↦ ∑ p ∈ pairs N, ‖sideSum (famSet Qs k) (βn n) Λ' p‖ ^ 2) atTop
      (𝓝 (∑ p ∈ pairs N, ‖dualVec Qs k T Λ β p‖ ^ 2)) :=
    tendsto_finsetSum _ fun p _ ↦ ((hlim1 p).norm).pow 2
  exact le_of_tendsto_of_tendsto' hlimL (hlim2.const_mul D) fun n ↦ h _ (hadm n)
