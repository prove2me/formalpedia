-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_eventualC1_of_lateSupClose
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:18:34.383972+00:00
-- url     : https://prove2.me/submissions/be8e6d64-1dbd-4c4f-bc1c-7900faa5e69e

import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_af.hex_28.Def_Chemotaxis_Paper3_IntervalDomainMSectorial
import Mathlib
import Theorems.hex_fe.hex_ce.Thm_Chemotaxis_Paper2_IntervalDomainMContinuation_timeShiftInitialTraceM
import Theorems.hex_66.hex_55.Thm_Chemotaxis_Paper2_TimeShift_regularityTimeShiftWorks
import Theorems.hex_14.hex_3b.Thm_Chemotaxis_Paper3_intervalDomainMSupToStrongBasinEntry
import Theorems.hex_5a.hex_00.Thm_Chemotaxis_Paper3_intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
@[simp] theorem intervalDomainMSectorialStabilityNorms_c1Distance
    (f g : intervalDomainM.Point → ℝ) :
    intervalDomainMSectorialStabilityNorms.c1Distance f g =
      intervalDomainSectorialC1Distance f g := rfl
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Autonomy of the faithful general-`m` equation under a positive time
shift. -/
theorem classicalSolution_timeShiftM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ0 : 0 < τ) (hτT : τ < T) :
    IsPaper2ClassicalSolution intervalDomainM p (T - τ)
      (fun t x => u (t + τ) x) (fun t x => v (t + τ) x) := by
  obtain ⟨_, hreg, hposu, hposv, hpdeu, hpdev, hneu⟩ := hsol
  refine IsPaper2ClassicalSolution.of_components (by linarith)
    (Chemotaxis.Paper2.TimeShift.regularityTimeShiftWorks hreg hτ0 hτT)
    ?_ ?_ ?_ ?_ ?_
  · intro t x ht0 htT
    exact hposu (t + τ) x (by linarith) (by linarith)
  · intro t x ht0 htT
    exact hposv (t + τ) x (by linarith) (by linarith)
  · intro t x ht0 htT hx
    have hpde := hpdeu (t + τ) x (by linarith) (by linarith) hx
    simp only [intervalDomainM] at hpde ⊢
    change deriv (fun s => u (s + τ) x) t = _
    rw [deriv_comp_add_const (f := fun s => u s x) (a := τ) t]
    exact hpde
  · intro t x ht0 htT hx
    exact hpdev (t + τ) x (by linarith) (by linarith) hx
  · intro t x ht0 htT hx
    exact hneu (t + τ) x (by linarith) (by linarith) hx
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Every positive-time slice of a faithful solution is a paper-positive
datum. -/
theorem classicalSolution_slice_paperPositiveInitialDatumM
    {p : CM2Params} {T τ : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    PaperPositiveInitialDatum intervalDomainM (u τ) := by
  have hcontOn :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hτ
  have hcont : Continuous (u τ) := by
    have hcomp := hcontOn.comp_continuous continuous_subtype_val
      (fun x : intervalDomainPoint => x.2)
    exact hcomp.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hbdd :=
    Chemotaxis.Paper2.IntervalDomainM.solution_slice_abs_bddAbove hsol hτ
  refine ⟨⟨by exact hbdd, hcont⟩, ?_⟩
  have : CompactSpace intervalDomainPoint :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : (Set.univ : Set intervalDomainPoint).Nonempty :=
    ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn hne hcont.continuousOn
  exact ⟨u τ x₀, hsol.u_pos_prime hτ.1 hτ.2,
    fun x => hx₀ (Set.mem_univ x)⟩
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Fully closed faithful general-`m` Stage-B orbit bound, assembled from the
committed basin entry and the committed Stage-B reduction.  (Named after the
Theorem 2.4 chain to keep this file independent of the parallel
Theorem 2.2 assembly work.) -/
theorem intervalDomainM_thm24_weakSupOrbitBound
    (p : CM2Params) :
    IntervalDomainMWeakSupEventualSpectralSemigroupOrbitBound p :=
  intervalDomainM_weakSupEventualSpectralSemigroupOrbitBound_of_basinEntry
    p (intervalDomainMSupToStrongBasinEntry p)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A paper-positive datum is in particular a positive datum. -/
theorem positiveInitialDatum_of_paperPositiveInitialDatumM
    {u₀ : intervalDomainPoint → ℝ}
    (h : PaperPositiveInitialDatum intervalDomainM u₀) :
    PositiveInitialDatum intervalDomainM u₀ := by
  rcases h with ⟨hadm, η, hη, hfloor⟩
  exact ⟨hadm, fun x _hx => lt_of_lt_of_le hη (hfloor x)⟩
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint
open Chemotaxis.Paper2.IntervalDomainMContinuation (classicalSolution_slice_paperPositiveInitialDatumM) in

theorem solution
    (p : CM2Params)
    {uStar vStar : ℝ}
    (ha : 0 < p.a)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hstable : LinearlyStable unitIntervalNeumannSpectrum p uStar vStar)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    (hlate : ∀ eps : ℝ, 0 < eps → ∃ t, 1 ≤ t ∧
      SupCloseToConstant intervalDomainM (u t) uStar eps) :
    ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
      EventualExponentialC1ConvergenceWith
        intervalDomainM intervalDomainMSectorialStabilityNorms
          u v uStar vStar C rate t₀ := by
  rcases intervalDomainM_thm24_weakSupOrbitBound p uStar vStar ha heq hstable
    with ⟨delta, hdelta, C, hC, rate, hrate, delay, hdelay, hbound⟩
  obtain ⟨tau, htauLB, hclose⟩ := hlate delta hdelta
  have htau : 0 < tau := lt_of_lt_of_le one_pos htauLB
  have hsol := huv.classical (tau + 1) (by linarith)
  have hpid : PositiveInitialDatum intervalDomainM (u tau) :=
    positiveInitialDatum_of_paperPositiveInitialDatumM
      (classicalSolution_slice_paperPositiveInitialDatumM
        hsol ⟨htau, by linarith⟩)
  let us : ℝ → intervalDomainPoint → ℝ := fun t x => u (t + tau) x
  let vs : ℝ → intervalDomainPoint → ℝ := fun t x => v (t + tau) x
  have hshiftGlobal :
      IsPaper2GlobalClassicalSolution intervalDomainM p us vs := by
    intro T hT
    have hsum : 0 < T + tau := by linarith
    have hsolT := huv.classical (T + tau) hsum
    have hshift :=
      Chemotaxis.Paper2.IntervalDomainMContinuation.classicalSolution_timeShiftM
        hsolT htau (by linarith)
    rw [add_sub_cancel_right] at hshift
    exact hshift
  have hshiftTrace : InitialTrace intervalDomainM (u tau) us := by
    exact Chemotaxis.Paper2.IntervalDomainMContinuation.timeShiftInitialTraceM
      hsol htau (by linarith)
  have hshiftBound := hbound (u tau) hpid hclose us vs
    hshiftGlobal hshiftTrace
  let Cshift : ℝ := C * Real.exp (rate * tau)
  let t₀ : ℝ := tau + delay
  have hCshift : 0 < Cshift := mul_pos hC (Real.exp_pos _)
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  refine ⟨Cshift, hCshift, rate, hrate, t₀, ht₀, ?_⟩
  intro t htt₀
  let s : ℝ := t - tau
  have hdelayS : delay ≤ s := by dsimp [s, t₀] at *; linarith
  have hsEq : s + tau = t := by dsimp [s]; ring
  have hdecay := hshiftBound s hdelayS
  have hexpShift : Real.exp (-rate * s) =
      Real.exp (rate * tau) * Real.exp (-rate * t) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [s]
    ring
  calc
    intervalDomainSectorialC1Distance (u t) (fun _ => uStar) +
        intervalDomainSectorialC1Distance (v t) (fun _ => vStar) ≤
      C * Real.exp (-rate * s) := by
        have hdecay' : intervalDomainSectorialC1Distance (u (s + tau)) (fun _ => uStar) +
            intervalDomainSectorialC1Distance (v (s + tau)) (fun _ => vStar) ≤
            C * Real.exp (-rate * s) := hdecay
        rw [hsEq] at hdecay'
        exact hdecay'
    _ = Cshift * Real.exp (-rate * t) := by
      rw [hexpShift]
      dsimp [Cshift]
      ring
