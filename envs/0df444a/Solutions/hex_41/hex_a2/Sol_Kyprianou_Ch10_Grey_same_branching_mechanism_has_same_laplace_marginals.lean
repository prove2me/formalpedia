-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.same_branching_mechanism_has_same_laplace_marginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:15:43.801487+00:00
-- url     : https://prove2.me/submissions/f2b4b6a5-b791-468d-9e63-7cf2128af317

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_1e.hex_8b.Thm_Kyprianou_Ch10_Grey_branching_cumulant_parameter_continuity
import Theorems.hex_f8.hex_72.Thm_Kyprianou_Ch10_Grey_branching_ode_unique_for_continuous_cumulants
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : CSBPRaw Ω₁) (Z : CSBPRaw Ω₂) (T : Mechanism.Parameters)
    (u v : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hv : Mechanism.HasCumulantODE v T)
    (hYu : ∀ x t q : Time, laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (hZv : ∀ x t q : Time, laplace Z x t q = expNegMass (v t q).toNNReal (x : Mass))
    (x t q : Time) :
    laplace Y x t q = laplace Z x t q := by
  let U := fun t q : Time => (u t q).toNNReal
  let V := fun t q : Time => (v t q).toNNReal
  have hU : HasCumulant Y U := hYu
  have hV : HasCumulant Z V := hZv
  have ht := t.coe_nonneg
  have hcu : Continuous (u t) := by
    have hc := NNReal.continuous_coe.comp (Kyprianou.Ch10.Grey.branching_cumulant_parameter_continuity Y U hU t).1
    have he : (fun θ => (U t θ : ℝ)) = u t := by
      funext θ
      exact Real.coe_toNNReal _ (hu.2 t ht θ).1
    exact he ▸ hc
  have hcv : Continuous (v t) := by
    have hc := NNReal.continuous_coe.comp (Kyprianou.Ch10.Grey.branching_cumulant_parameter_continuity Z V hV t).1
    have he : (fun θ => (V t θ : ℝ)) = v t := by
      funext θ
      exact Real.coe_toNNReal _ (hv.2 t ht θ).1
    exact he ▸ hc
  rw [hYu, hZv, Kyprianou.Ch10.Grey.branching_ode_unique_for_continuous_cumulants T u v hu hv t ht hcu hcv q]
