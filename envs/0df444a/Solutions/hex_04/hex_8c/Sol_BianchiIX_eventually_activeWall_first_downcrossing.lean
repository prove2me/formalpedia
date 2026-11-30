-- Prove2me | solution 1 for BianchiIX.eventually_activeWall_first_downcrossing
-- status  : ACCEPTED   (prove)
-- author  : @trppppp
-- created : 2026-11-05T07:07:31.825754+00:00
-- url     : https://prove2.me/submissions/0a0b059e-d963-4548-9984-49bd42bace60

import Definitions.hex_46.hex_2a.Def_BianchiIX_Dynamics_Normalized
import Definitions.hex_aa.hex_9b.Def_BianchiIX_Dynamics_ProjectiveRegularity
import Definitions.hex_30.hex_8e.Def_BianchiIX_Dynamics_MaximalFlow
import Definitions.hex_b2.hex_e9.Def_BianchiIX_Dynamics_FlowRegularity
import Definitions.hex_d8.hex_41.Def_BianchiIX_Dynamics_Events
import Theorems.hex_11.hex_07.Thm_BianchiIX_contDiffAt_projectiveActiveWall
import Theorems.hex_16.hex_74.Thm_BianchiIX_continuousAt_activeWall_event_rate
import Theorems.hex_ee.hex_d5.Thm_BianchiIX_eventually_forall_movingInterval
import Theorems.hex_24.hex_1d.Thm_BianchiIX_normalizedMaxCurve_regular
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

section
noncomputable section
open BianchiIX
open Set Filter Metric
open scoped Topology

private theorem BianchiIX.isOpen_normalizedFlowDomain (t₀ : ℝ) : IsOpen (normalizedFlowDomain t₀) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  exact mem_interior_iff_mem_nhds.mp (normalizedMaxCurve_regular hz).1

end
end

/-- Avoidance or positive crossing speed before the exit preserves the first negative crossing. -/
theorem solution {x : NormalizedState}
    {τ : NormalizedState → ℝ} {t₀ s η : ℝ}
    (hcτ : ContinuousAt τ x) (hst : s < τ x)
    (hreg : ∀ t ∈ Icc s (τ x), t ∈ normalizedMaxDomain x t₀ ∧ 0 < 1 + normalizedMaxCurve x t₀ t 0)
    (hbefore : ∀ t ∈ Ico s (τ x),
      projectiveActiveWall (normalizedMaxCurve x t₀ t) ≠ η ∨
        0 < normalizedEventRate projectiveActiveWall x t₀ t)
    (hhit : ∀ᶠ y in 𝓝 x, projectiveActiveWall (normalizedMaxCurve y t₀ (τ y)) = η ∧
      normalizedEventRate projectiveActiveWall y t₀ (τ y) < 0)
    (huniq : ∀ᶠ z : NormalizedState × ℝ in 𝓝 (x, τ x),
      projectiveActiveWall (normalizedMaxCurve z.1 t₀ z.2) = η → τ z.1 = z.2) :
    ∀ᶠ y in 𝓝 x,
      IsLeast {t | s < t ∧ t ∈ normalizedMaxDomain y t₀ ∧
        projectiveActiveWall (normalizedMaxCurve y t₀ t) = η ∧
        normalizedEventRate projectiveActiveWall y t₀ t < 0} (τ y) ∧
      (∀ t ∈ Icc s (τ y), t ∈ normalizedMaxDomain y t₀ ∧ 0 < 1 + normalizedMaxCurve y t₀ t 0) := by
  have H : ∀ᶠ y in 𝓝 x, ∀ u ∈ Icc 0 (τ y - s),
      s + u ∈ normalizedMaxDomain y t₀ ∧ 0 < 1 + normalizedMaxCurve y t₀ (s + u) 0 ∧
      (projectiveActiveWall (normalizedMaxCurve y t₀ (s + u)) = η →
        normalizedEventRate projectiveActiveWall y t₀ (s + u) < 0 → s + u = τ y) := by
    apply eventually_forall_movingInterval (hcτ.sub continuousAt_const) (sub_pos.mpr hst)
    intro u hu
    change u ∈ Icc 0 (τ x - s) at hu
    have hv : s + u ∈ Icc s (τ x) := ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
    have hflow := (normalizedMaxCurve_regular (hreg _ hv).1).2.continuousAt
    have hAc : ContinuousAt (fun z : NormalizedState × ℝ => 1 + normalizedMaxCurve z.1 t₀ z.2 0) (x, s + u) :=
      continuousAt_const.add (continuousAt_pi.mp hflow 0)
    have hgc : ContinuousAt (fun z : NormalizedState × ℝ =>
        projectiveActiveWall (normalizedMaxCurve z.1 t₀ z.2)) (x, s + u) :=
      ContinuousAt.comp (g := projectiveActiveWall)
        (f := fun z : NormalizedState × ℝ => normalizedMaxCurve z.1 t₀ z.2)
        (contDiffAt_projectiveActiveWall 1 (ne_of_gt (hreg _ hv).2)).continuousAt hflow
    have hlocal : ∀ᶠ z : NormalizedState × ℝ in 𝓝 (x, s + u),
        projectiveActiveWall (normalizedMaxCurve z.1 t₀ z.2) = η →
        normalizedEventRate projectiveActiveWall z.1 t₀ z.2 < 0 → z.2 = τ z.1 := by
      by_cases heq : s + u = τ x
      · rw [heq]
        exact huniq.mono fun _ h hhit _ => (h hhit).symm
      · rcases hbefore _ ⟨hv.1, lt_of_le_of_ne hv.2 heq⟩ with havoid | hpos
        · exact (hgc.eventually_ne havoid).mono fun _ h hhit _ => (h hhit).elim
        · have Hrate := (continuousAt_activeWall_event_rate (hreg _ hv).1
            (ne_of_gt (hreg _ hv).2)).eventually (isOpen_Ioi.mem_nhds hpos)
          exact Hrate.mono fun _ h _ hneg => (not_lt_of_ge h.le hneg).elim
    have hdom : ∀ᶠ z : NormalizedState × ℝ in 𝓝 (x, s + u), z.2 ∈ normalizedMaxDomain z.1 t₀ :=
      (isOpen_normalizedFlowDomain t₀).mem_nhds (hreg _ hv).1
    have hshift : ContinuousAt (fun z : NormalizedState × ℝ => (z.1, s + z.2)) (x, u) :=
      continuousAt_fst.prodMk (continuousAt_const.add continuousAt_snd)
    exact hshift.eventually (hdom.and ((hAc.eventually (isOpen_Ioi.mem_nhds (hreg _ hv).2)).and hlocal))
  filter_upwards [H, hcτ.eventually (isOpen_Ioi.mem_nhds hst), hhit] with y hy hsy hhit_y
  have Ht (t : ℝ) (ht : t ∈ Icc s (τ y)) :
      t ∈ normalizedMaxDomain y t₀ ∧ 0 < 1 + normalizedMaxCurve y t₀ t 0 ∧
      (projectiveActiveWall (normalizedMaxCurve y t₀ t) = η →
        normalizedEventRate projectiveActiveWall y t₀ t < 0 → t = τ y) := by
    simpa only [add_sub_cancel] using hy (t - s)
      ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s⟩
  refine ⟨⟨⟨hsy, (Ht _ ⟨hsy.le, le_rfl⟩).1, hhit_y⟩, ?_⟩,
    fun t ht => ⟨(Ht t ht).1, (Ht t ht).2.1⟩⟩
  intro t ht
  by_contra! hlt
  exact (ne_of_lt hlt) ((Ht t ⟨ht.1.le, hlt.le⟩).2.2 ht.2.2.1 ht.2.2.2)
