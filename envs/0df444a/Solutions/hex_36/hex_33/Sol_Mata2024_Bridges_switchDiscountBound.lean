-- Prove2me | solution 1 for Mata2024.Bridges.switchDiscountBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:30:33.390734+00:00
-- url     : https://prove2.me/submissions/0d71d73f-4ebb-4b11-baad-7254109bb1e2

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) :
    ∃ a b : ℝ, 0 < a ∧ (∀ i, a ≤ S.q i ∧ S.q i ≤ b) ∧
      ∀ i, ∀ᵐ ω ∂S.Pmap i,
        Measurable (fun t : ℝ => S.q (S.H t.toNNReal ω)) ∧
        ∀ t : ℝ≥0,
          Real.exp (-b*(t:ℝ)) ≤ discount S t ω ∧ discount S t ω ≤ Real.exp (-a*(t:ℝ)) := by
  classical
  haveI : Nonempty E := hS.1
  let V := Set.range S.q
  have hFin : V.Finite := Set.finite_range _
  have hn : V.Nonempty := Set.range_nonempty _
  let a := sInf V
  let b := sSup V
  have haM : a ∈ V := hn.csInf_mem hFin
  obtain ⟨i₀,hi₀⟩ := haM
  have ha : 0 < a := hi₀ ▸ (hS.2.2.1 i₀).2.2.1
  have hq (j : E) : a ≤ S.q j ∧ S.q j ≤ b :=
    ⟨csInf_le hFin.bddBelow (mem_range_self j),le_csSup hFin.bddAbove (mem_range_self j)⟩
  refine ⟨a,b,ha,hq,?_⟩
  intro i
  filter_upwards [hS.2.2.2.2.2.2.1 i] with ω ho
  have hd := ho.2.2.1
  have hB (t : ℝ≥0) : BddAbove {n : ℕ | epoch S n ω ≤ t} := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.eventually_gt_atTop t)
    refine ⟨N,?_⟩
    intro n hn
    by_contra! h
    exact (hN n h.le).not_ge hn
  have hN (t : ℝ≥0) : {n : ℕ | epoch S n ω ≤ t}.Nonempty := ⟨0,by simp [epoch]⟩
  have hmono : Monotone (fun t => segmentIndex S t ω) := by
    intro s t hst
    exact csSup_le_csSup (hB t) (hN s) (fun n hn => hn.trans hst)
  let Y (t : ℝ) := S.q (S.H t.toNNReal ω)
  have he : Y = (fun t : ℝ => S.q (S.state (segmentIndex S t.toNNReal ω) ω)) := by
    funext t
    dsimp [Y]
    rw [(ho.2.2.2 t.toNNReal).1]
  have hm : Measurable Y := by
    rw [he]
    have hF : Measurable (fun n : ℕ => S.q (S.state n ω)) := measurable_of_countable _
    exact hF.comp (hmono.measurable.comp measurable_real_toNNReal)
  refine ⟨hm,?_⟩
  intro t
  have hI : IntervalIntegrable Y volume 0 (t:ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
    unfold IntegrableOn
    letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) (t:ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound hm.aestronglyMeasurable (max |a| |b|) ?_
    exact Eventually.of_forall (fun u => by
      rw [Real.norm_eq_abs]
      change |S.q (S.H u.toNNReal ω)| ≤ _
      exact abs_le.mpr ⟨by linarith [(hq (S.H u.toNNReal ω)).1,neg_abs_le a,le_max_left |a| |b|],
        (hq (S.H u.toNNReal ω)).2.trans ((le_abs_self b).trans (le_max_right _ _))⟩)
  have hLo : a*(t:ℝ) ≤ ∫ u in (0:ℝ)..(t:ℝ), Y u := by
    have H := intervalIntegral.integral_mono_on t.coe_nonneg intervalIntegrable_const hI
      (fun u _ => (hq (S.H u.toNNReal ω)).1)
    simpa [intervalIntegral.integral_const,mul_comm] using H
  have hHi : (∫ u in (0:ℝ)..(t:ℝ), Y u) ≤ b*(t:ℝ) := by
    have H := intervalIntegral.integral_mono_on t.coe_nonneg hI intervalIntegrable_const
      (fun u _ => (hq (S.H u.toNNReal ω)).2)
    simpa [intervalIntegral.integral_const,mul_comm] using H
  change Real.exp (-b*(t:ℝ)) ≤ Real.exp (-(∫ u in (0:ℝ)..(t:ℝ), Y u)) ∧
    Real.exp (-(∫ u in (0:ℝ)..(t:ℝ), Y u)) ≤ Real.exp (-a*(t:ℝ))
  exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩
