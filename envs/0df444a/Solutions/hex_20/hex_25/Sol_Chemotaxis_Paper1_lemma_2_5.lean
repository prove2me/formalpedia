-- Prove2me | solution 1 for Chemotaxis.Paper1.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:39:01.655052+00:00
-- url     : https://prove2.me/submissions/e92d6192-63bd-42bd-bcf8-d57123667310

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup
import Theorems.hex_f4.hex_c9.Thm_Chemotaxis_Paper1_Lemma_2_5_with_explicit_k

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem ExponentialWeight.weight_nonneg (psi : ExponentialWeight) (x : ℝ) :
    0 ≤ psi.weight x :=
  le_of_lt (psi.pos x)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Explicit-k Lemma 2.5 with the right-hand side written in the original
Paper1 power form `u^(γp)`.  The proof is just the nonnegative-base identity
`(u^γ)^p = u^(γp)` on top of `Lemma_2_5_with_explicit_k`. -/
theorem Lemma_2_5_with_explicit_k_original_power
    (psi : ExponentialWeight) {pExp gamma l mu k : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hpExp : 1 ≤ pExp)
    (hgamma : 0 < gamma) (hk_nn : 0 ≤ k)
    (hk_lt : k < Real.sqrt l)
    (hk_bound : ∀ z, |deriv psi.weight z| ≤ k * psi.weight z)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (hu_nn : ∀ y, 0 ≤ u y)
    (hint_hyp :
      Integrable
        (fun x : ℝ => (u x) ^ (gamma * pExp) * psi.weight x)) :
    Integrable
      (fun x : ℝ =>
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x) ∧
    ∫ x : ℝ,
        |deriv (fun z => Psi (fun y => (u y) ^ gamma) l mu z) x| ^ pExp *
          psi.weight x ≤
      ((Real.sqrt l) ^ pExp *
          ((mu / (2 * Real.sqrt l)) ^ pExp *
            (2 / Real.sqrt l) ^ (pExp - 1) *
            (2 / (Real.sqrt l - k)))) *
        ∫ x : ℝ, (u x) ^ (gamma * pExp) * psi.weight x := by
  have hpow_eq :
      (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x) =
        (fun x : ℝ => (u x) ^ (gamma * pExp) * psi.weight x) := by
    funext x
    rw [← Real.rpow_mul (hu_nn x) gamma pExp]
  have hint_explicit :
      Integrable
        (fun x : ℝ => ((u x) ^ gamma) ^ pExp * psi.weight x) := by
    rw [hpow_eq]
    exact hint_hyp
  obtain ⟨hLHS_int, hmain⟩ :=
    Lemma_2_5_with_explicit_k psi hl hmu hpExp hgamma hk_nn hk_lt
      hk_bound hu hu_nn hint_explicit
  refine ⟨hLHS_int, ?_⟩
  have hintegral_eq :
      (∫ x : ℝ, ((u x) ^ gamma) ^ pExp * psi.weight x) =
        ∫ x : ℝ, (u x) ^ (gamma * pExp) * psi.weight x := by
    rw [hpow_eq]
  rw [hintegral_eq] at hmain
  exact hmain
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem solution : Lemma_2_5 := by
  intro pExp gamma l mu hpExp hgamma hl hmu
  set s : ℝ := Real.sqrt l with hs_def
  have hs_pos : 0 < s := by
    rw [hs_def]
    exact Real.sqrt_pos.mpr hl
  refine ⟨s / 2, by positivity, ?_⟩
  set C : ℝ :=
    s ^ pExp *
      ((mu / (2 * s)) ^ pExp *
        (2 / s) ^ (pExp - 1) *
        (4 / s)) with hC_def
  refine ⟨C, ?_, ?_⟩
  · have hCouter_pos : 0 < s ^ pExp :=
      Real.rpow_pos_of_pos hs_pos _
    have hC1_pos : 0 < (mu / (2 * s)) ^ pExp :=
      Real.rpow_pos_of_pos (by positivity) _
    have hC2_pos : 0 < (2 / s) ^ (pExp - 1) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hC3_pos : 0 < 4 / s := by positivity
    positivity
  · intro k hk_nn hk_small u psi hu hu_nn hk_bound _hk_second hint
    have hk_lt_sqrt : k < Real.sqrt l := by
      rw [← hs_def]
      nlinarith
    obtain ⟨hLHS_int, hmain⟩ :=
      Lemma_2_5_with_explicit_k_original_power psi hl hmu (le_of_lt hpExp)
        hgamma hk_nn hk_lt_sqrt hk_bound hu hu_nn hint
    refine ⟨hLHS_int, le_trans hmain ?_⟩
    have hden_pos : 0 < s - k := by nlinarith
    have hkernel_le : 2 / (s - k) ≤ 4 / s := by
      rw [div_le_div_iff₀ hden_pos hs_pos]
      nlinarith
    set A : ℝ :=
      s ^ pExp * ((mu / (2 * s)) ^ pExp * (2 / s) ^ (pExp - 1)) with hA_def
    have hA_nn : 0 ≤ A := by
      positivity
    have hconst_le :
        (Real.sqrt l) ^ pExp *
            ((mu / (2 * Real.sqrt l)) ^ pExp *
              (2 / Real.sqrt l) ^ (pExp - 1) *
              (2 / (Real.sqrt l - k))) ≤
          C := by
      rw [← hs_def]
      calc
        s ^ pExp *
            ((mu / (2 * s)) ^ pExp *
              (2 / s) ^ (pExp - 1) * (2 / (s - k)))
            = A * (2 / (s - k)) := by
              rw [hA_def]
              ring
        _ ≤ A * (4 / s) := mul_le_mul_of_nonneg_left hkernel_le hA_nn
        _ = C := by
              rw [hA_def, hC_def]
              ring
    have hRHS_nonneg :
        0 ≤ ∫ x : ℝ, (u x) ^ (gamma * pExp) * psi.weight x := by
      refine integral_nonneg (fun x => ?_)
      exact mul_nonneg
        (Real.rpow_nonneg (hu_nn x) (gamma * pExp))
        (psi.weight_nonneg x)
    exact mul_le_mul_of_nonneg_right hconst_le hRHS_nonneg
