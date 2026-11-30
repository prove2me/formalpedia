-- Prove2me | solution 1 for AvramDividend.Classical.continuousQuadraticVariation_add_finiteVariation_stochlean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:44:45.613126+00:00
-- url     : https://prove2.me/submissions/b3da0bd8-fc12-4af2-8c45-4138dfa442b1

import Definitions.hex_68.hex_da.Def_StochLean_Probability_Process_Semimartingale_QuadraticCovariation_ContinuousPart_F000
import Definitions.hex_d0.hex_26.Def_SourceProof_29ce176e0a41eb350a93631c
import Definitions.hex_9d.hex_3b.Def_SourceProof_dd381a297e552784125931ec
import Definitions.hex_13.hex_70.Def_SourceProof_3266f92b2108293e91a89bfe
import Definitions.hex_9b.hex_79.Def_SourceProof_85f099f7bded05568c0ca1c5
import Definitions.hex_0d.hex_91.Def_SourceProof_27187552e7c655b929fb6618
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale X F P) (hY : IsSemimartingale Y F P)
    (hSum : IsSemimartingale (X + Y) F P)
    (hF : F.IsUsual P) (hv : HasFiniteVariationPaths Y P) :
    Indistinguishable (hSum.continuousQuadraticVariation hF)
      (hX.continuousQuadraticVariation hF) P := by
  have hAdd := Prove2MeSourceProof.h_29ce176e0a41eb350a93631c hX hY hF
  have hComm := Prove2MeSourceProof.h_dd381a297e552784125931ec hX hY hF
  have hCov := Prove2MeSourceProof.h_3266f92b2108293e91a89bfe hY hX hF
    (Prove2MeSourceProof.h_85f099f7bded05568c0ca1c5 hY hF hv)
  have hZero := Prove2MeSourceProof.h_27187552e7c655b929fb6618 hY hF hv
  filter_upwards [hAdd, hComm, hCov, hZero] with ω ha hc hv₁ hv₂
  intro t
  change hSum.continuousQuadraticVariation hF t ω = _
  have h := ha t
  change hSum.continuousQuadraticVariation hF t ω = _ at h
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc t, hv₁ t, hv₂ t,
    Pi.zero_apply, mul_zero, add_zero] using h
