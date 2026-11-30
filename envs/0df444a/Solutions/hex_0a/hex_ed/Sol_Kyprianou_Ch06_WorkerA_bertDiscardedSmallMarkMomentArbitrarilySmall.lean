-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertDiscardedSmallMarkMomentArbitrarilySmall
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:54:38.342657+00:00
-- url     : https://prove2.me/submissions/78c8f55f-7ee5-4ddd-85ea-19c827ba784d

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- The discarded small-mark first moment can be made arbitrarily small. -/
theorem solution (nu : Measure Real)
    (hfin : (∫⁻ u in Ioo (0 : Real) 1, ENNReal.ofReal u ∂nu) < ⊤)
    (e : Real) (he : 0 < e) (C : ENNReal) (hC : 0 < C) :
    ∃ d : Real, 0 < d ∧ d ≤ e ∧
      (∫⁻ u in Ioo (0 : Real) d, ENNReal.ofReal u ∂nu) ≤ C := by
  let d (n : Nat) : Real := 1 / ((n : Real)+1)
  let M := nu.restrict (Ioo (0 : Real) 1)
  let F (n : Nat) : Real → ENNReal := (Iio (d n)).indicator ENNReal.ofReal
  have hd (n : Nat) : 0 < d n := by dsimp [d]; positivity
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd1 (n : Nat) : d n ≤ 1 := by
    dsimp [d]
    exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := Real) n])
  have hm (n : Nat) : Measurable (F n) := (measurable_id.ennreal_ofReal).indicator measurableSet_Iio
  have hpoint : ∀ᵐ u ∂M, Tendsto (fun n => F n u) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hh := hd0.eventually (Iio_mem_nhds hu.1)
    have hconst : Tendsto (fun _ : Nat => (0 : ENNReal)) atTop (𝓝 0) := tendsto_const_nhds
    apply hconst.congr'
    filter_upwards [hh] with n hn
    change 0 = (Iio (d n)).indicator ENNReal.ofReal u
    exact (indicator_of_notMem (show u ∉ Iio (d n) from not_lt_of_ge hn.le) _).symm
  have hlim := tendsto_lintegral_filter_of_dominated_convergence
    (μ := M) (l := atTop) (F := F) (f := fun _ => 0) ENNReal.ofReal
    (Eventually.of_forall hm)
    (Eventually.of_forall fun n => Eventually.of_forall fun u => by
      change (Iio (d n)).indicator ENNReal.ofReal u ≤ ENNReal.ofReal u
      by_cases hu : u ∈ Iio (d n) <;> simp [hu])
    hfin.ne hpoint
  have hlim' : Tendsto (fun n => ∫⁻ u, F n u ∂M) atTop (𝓝 0) := by simpa using hlim
  have hevent := (hd0.eventually (Iio_mem_nhds he)).and
    (hlim'.eventually (Iio_mem_nhds hC))
  obtain ⟨n,hn,hcn⟩ := hevent.exists
  refine ⟨d n,hd n,hn.le,?_⟩
  have hEq : (∫⁻ u, F n u ∂M) = ∫⁻ u in Ioo (0 : Real) (d n), ENNReal.ofReal u ∂nu := by
    rw [show F n = (Iio (d n)).indicator ENNReal.ofReal from rfl,
      lintegral_indicator measurableSet_Iio]
    change (∫⁻ u, ENNReal.ofReal u ∂(nu.restrict (Ioo 0 1)).restrict (Iio (d n))) = _
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio (d n) ∩ Ioo (0 : Real) 1 = Ioo 0 (d n) := by
      ext u
      simp only [mem_inter_iff,mem_Ioo,mem_Iio]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le (hd1 n)⟩⟩
    rw [hset]
  rw [← hEq]
  exact hcn.le
