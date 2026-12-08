-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.floor_mesh_coordinates_and_values
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:50:13.655639+00:00
-- url     : https://prove2.me/submissions/9463c873-0b34-4be4-ad82-0a991c7c70b4

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem solution (z : ℝ → ℝ)
    (hz : ContinuousOn z (Ici 0)) (h : ℕ → ℝ)
    (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) (v : ℕ → ℕ → ℝ)
    (hApprox : ∀ T ε : ℝ, 0 ≤ T → 0 < ε →
      ∃ δ > 0, ∀ n j : ℕ, h n < δ → 0 < j → (j : ℝ)*h n ≤ T →
        |v n j - z (j*h n)| ≤ ε) :
    let I (x : ℝ) (n : ℕ) := ⌊x / h n⌋₊
    (∀ x > 0, ∀ᶠ n in atTop, 0 < I x n) ∧
    (∀ x > 0, Tendsto (fun n => (I x n : ℝ)*h n) atTop (𝓝 x)) ∧
    (∀ x > 0, Tendsto (fun n => v n (I x n)) atTop (𝓝 (z x))) := by
  dsimp only
  let I (x : ℝ) (n : ℕ) := ⌊x / h n⌋₊
  let Q (x : ℝ) (n : ℕ) := (I x n : ℝ)*h n
  have hpos (x : ℝ) (hx : 0 < x) : ∀ᶠ n in atTop, 0 < I x n := by
    filter_upwards [hlim.eventually_lt_const hx] with n hn
    exact Nat.floor_pos.mpr ((le_div_iff₀ (hh n)).mpr (by simpa using hn.le))
  have hQ (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 ≤ Q x n ∧ Q x n ≤ x ∧ x - Q x n < h n := by
    have H₁ := Nat.floor_le (div_nonneg hx.le (hh n).le)
    have H₂ := Nat.lt_floor_add_one (x / h n)
    rcases (div_lt_iff₀ (hh n)).mp H₂ with H₂
    simp only [add_mul, one_mul] at H₂
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hh n).le, (le_div_iff₀ (hh n)).mp H₁, by change x - ((I x n : ℝ)*h n) < h n; linarith⟩
  have hcoords (x : ℝ) (hx : 0 < x) : Tendsto (Q x) atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε] with n hn
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hQ x hx n).2.1)]
    exact ((hQ x hx n).2.2).trans hn
  refine ⟨hpos, hcoords, ?_⟩
  intro x hx
  have hcross : Tendsto (fun n => z (Q x n)) atTop (𝓝 (z x)) := by
    have H : Tendsto (Q x) atTop (𝓝[Ici 0] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hcoords x hx, Eventually.of_forall (fun n => (hQ x hx n).1)⟩
    exact (hz x (mem_Ici.mpr hx.le)).tendsto.comp H
  have hdiff : Tendsto (fun n => v n (I x n) - z (Q x n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := hApprox x (ε/2) hx.le (by positivity)
    filter_upwards [hlim.eventually_lt_const hδ, hpos x hx] with n hn hi
    rw [Real.dist_eq, sub_zero]
    exact (H n (I x n) hn hi (hQ x hx n).2.1).trans_lt (by linarith)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hcross
