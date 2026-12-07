-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.laplace_deficit_determines_first_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:52:23.261384+00:00
-- url     : https://prove2.me/submissions/ecd92ec0-8d5b-466e-acbe-9a83227e03e1

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_de.hex_8f.Thm_Kyprianou_Ch10_Bridges_survival_ratio_bound_forces_integrable_observation
import Theorems.hex_37.hex_48.Thm_Kyprianou_Ch10_Bridges_integrated_small_rate_survival_ratio
import Theorems.hex_e1.hex_0d.Thm_Kyprianou_Ch10_Bridges_normalized_clock_deficit
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Time) (hZ : Measurable Z) (x : Time) (hx : 0 < x) (m : ℝ)
    (hlim : Tendsto (fun q : Time => (1 - ∫ w, Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂P) /
        (1 - Real.exp (-((q : ℝ) * (x : ℝ)))))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds m)) :
    Integrable (fun w => (Z w : ℝ)) P ∧ (∫ w, (Z w : ℝ) ∂P) = (x : ℝ) * m := by
  let l := nhdsWithin (0 : Time) (Ioi 0)
  let A := fun (q : Time) (w : Ω) => Real.exp (-((q : ℝ) * (Z w : ℝ)))
  let d := fun q : Time => 1 - Real.exp (-((q : ℝ) * (x : ℝ)))
  let f := fun q w => (1 - A q w) / d q
  let L := fun q => (1 - ∫ w, A q w ∂P) / d q
  have hd (q : Time) (hq : 0 < q) : 0 < d q := by
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (mul_pos (by exact_mod_cast hq) (by exact_mod_cast hx)))
  have hA (q : Time) : Integrable (A q) P := by
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · have hm : Measurable (A q) := by dsimp [A]; fun_prop
      exact hm.aestronglyMeasurable
    · exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg q.coe_nonneg (Z w).coe_nonneg))
  have he (q : Time) : (∫ w, f q w ∂P) = L q := by
    dsimp [f,L]
    rw [integral_div,integral_sub (integrable_const _) (hA q)]
    simp
  have hb : ∀ᶠ q : Time in l, (∫⁻ w, ENNReal.ofReal (f q w) ∂P) ≤ ENNReal.ofReal (m+1) := by
    filter_upwards [hlim.eventually (eventually_lt_nhds (show m < m+1 by linarith)),
      self_mem_nhdsWithin] with q hq1 (hq : (0 : Time) < q)
    rw [(Kyprianou.Ch10.Bridges.normalized_clock_deficit P Z hZ q (d q) (hd q hq)).2,
      show (∫ w, f q w ∂P) = _ from he q]
    exact ENNReal.ofReal_le_ofReal hq1.le
  have hI := Kyprianou.Ch10.Bridges.survival_ratio_bound_forces_integrable_observation P Z hZ x hx
    id tendsto_id (ENNReal.ofReal (m+1)) ENNReal.ofReal_ne_top hb
  have hL := Kyprianou.Ch10.Bridges.integrated_small_rate_survival_ratio P Z hZ hI x hx
  have hlim' : Tendsto (fun q => ∫ w, f q w ∂P) l (nhds m) :=
    hlim.congr' (Eventually.of_forall fun q => (he q).symm)
  have hmean : (∫ w, (Z w : ℝ)/(x : ℝ) ∂P) = m := tendsto_nhds_unique hL hlim'
  rw [integral_div] at hmean
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  exact ⟨hI,(div_eq_iff hxR).mp hmean |>.trans (mul_comm _ _)⟩
