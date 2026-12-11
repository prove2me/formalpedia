-- Prove2me | solution 1 for Mata2024.Bridges.coreSupremumReflectedOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:15:36.893956+00:00
-- url     : https://prove2.me/submissions/36f644a8-c0b9-435d-86fe-e472981646b8

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_1c.hex_23.Thm_Kyprianou_Ch08_StageB_supremumReflectedPotentialNonsingularV1
import Theorems.hex_d8.hex_25.Thm_Mata2024_Bridges_killedOccupationMeasureFinite
import Theorems.hex_e3.hex_01.Thm_Mata2024_Bridges_killedOccupationRealReadback
import Theorems.hex_b9.hex_be.Thm_Mata2024_Bridges_supremumReflectedIntegralFormula
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ→ℝ) (W : ℝ→ℝ→ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) (hW : HasSourceScaleFamily ψ W)
    (q b x C : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b) (hC : 0≤C)
    (hCw : Continuous (W q)) (hM : Monotone (W q)) (h0 : W q 0=0)
    (hD : ∀ t>0,DifferentiableAt ℝ (W q) t) (hd : 0<deriv (W q) b)
    (hK : ∀ y∈Ioo 0 b,0≤W q x*deriv (W q) (b-y)/deriv (W q) b-W q (x-y))
    (hX : Measurable (fun p : ℝ≥0×Ω => reflectAtSup D.X (b-x) p.1 p.2))
    (hT : Measurable (fun ω => (reflectedSupExit D.X (b-x) b ω:ℝ≥0∞)))
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (t.toNNReal:WithTop ℝ≥0)<reflectedSupExit D.X (b-x) b ω
      then Real.exp (-q*t)*f (b-reflectAtSup D.X (b-x) t.toNNReal ω) else 0 ∂volume ∂P) =
      W q x*(∫ y in Ioo (0:ℝ) b,deriv (W q) y / deriv (W q) b*f (b-y))-
        ∫ y in Ioo (0:ℝ) b,f y*W q (x-y) := by
  let U := supremumReflectedScaleResolvent W q (b-x) b
  let Y := reflectAtSup D.X (b-x)
  let T := reflectedSupExit D.X (b-x) b
  have hb : 0<b := hx.1.trans hx.2
  have he : derivWithin (W q) (Ici b) b=deriv (W q) b :=
    (hD b hb).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici b)
  have hU := Kyprianou.Ch08.StageB.supremumReflectedPotentialNonsingularV1 Ω P D ψ W hψ hW
    q (b-x) b hq.le hb (sub_nonneg.mpr hx.2.le) (sub_lt_self _ hx.1) (by rwa [he])
  haveI : IsFiniteMeasure U := Mata2024.Bridges.killedOccupationMeasureFinite P Y hX q hq T hT U hU.2.2.2.2
  have H := Mata2024.Bridges.killedOccupationRealReadback P Y hX q C hq hC T hT U hU.2.2.2.2
    (fun y => f (b-y)) (hf.comp (measurable_const.sub measurable_id)) (fun y => hB (b-y))
  exact H.trans (Mata2024.Bridges.supremumReflectedIntegralFormula q b x C hx hC W hCw hM h0 hD hK f hf (fun y _ => hB y))
