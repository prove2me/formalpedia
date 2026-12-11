-- Prove2me | solution 1 for Mata2024.Bridges.coreInfimumReflectedOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:15:57.081129+00:00
-- url     : https://prove2.me/submissions/31218b20-18f6-4b13-b596-3b3ac9061947

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_b7.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceInfimumReflectedPotentialPositiveDiscountV1
import Theorems.hex_d8.hex_25.Thm_Mata2024_Bridges_killedOccupationMeasureFinite
import Theorems.hex_e3.hex_01.Thm_Mata2024_Bridges_killedOccupationRealReadback
import Theorems.hex_77.hex_c3.Thm_Mata2024_Bridges_infimumReflectedIntegralFormula
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ→ℝ) (W : ℝ→ℝ→ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) (hW : HasSourceScaleFamily ψ W)
    (q b x C : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b) (hC : 0≤C) (hCw : Continuous (W q))
    (hK : ∀ y∈Ioo 0 b,0≤W q (b-y)*Zscale q (W q) (b-x)/Zscale q (W q) b-W q ((b-x)-y))
    (hX : Measurable (fun p : ℝ≥0×Ω => reflectAtInf D.X (b-x) p.1 p.2))
    (hT : Measurable (fun ω => (reflectedInfExit D.X (b-x) b ω:ℝ≥0∞)))
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (t.toNNReal:WithTop ℝ≥0)<reflectedInfExit D.X (b-x) b ω
      then Real.exp (-q*t)*f (b-reflectAtInf D.X (b-x) t.toNNReal ω) else 0 ∂volume ∂P) =
      Zscale q (W q) (b-x)*(∫ y in Ioo (0:ℝ) b,W q (b-y)/Zscale q (W q) b*f (b-y))-
        ∫ y in Ioo (0:ℝ) b,f (b-y)*W q ((b-x)-y) := by
  let U := (volume.restrict (Ico (0:ℝ) b)).withDensity
      (fun y => ENNReal.ofReal (W q (b-y)*Zscale q (W q) (b-x)/Zscale q (W q) b-W q ((b-x)-y)))
  let Y := reflectAtInf D.X (b-x)
  let T := reflectedInfExit D.X (b-x) b
  have hb : 0<b := hx.1.trans hx.2
  have hU := Kyprianou.Ch08.StageB.sourceInfimumReflectedPotentialPositiveDiscountV1 Ω P D ψ W hψ hW
    q (b-x) b hq hb (sub_nonneg.mpr hx.2.le) (sub_lt_self _ hx.1)
  haveI : IsFiniteMeasure U := Mata2024.Bridges.killedOccupationMeasureFinite P Y hX q hq T hT U hU.2.2.2.2
  have H := Mata2024.Bridges.killedOccupationRealReadback P Y hX q C hq hC T hT U hU.2.2.2.2
    (fun y => f (b-y)) (hf.comp (measurable_const.sub measurable_id)) (fun y => hB (b-y))
  exact H.trans (Mata2024.Bridges.infimumReflectedIntegralFormula q b (b-x) C
    ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩ hC (W q) hCw f hf (fun y _ => hB y) hK)
