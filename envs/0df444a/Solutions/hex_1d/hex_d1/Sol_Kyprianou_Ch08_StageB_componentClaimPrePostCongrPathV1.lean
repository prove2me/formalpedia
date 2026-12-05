-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.componentClaimPrePostCongrPathV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:54:06.027318+00:00
-- url     : https://prove2.me/submissions/7e0a03da-b3fe-438a-865f-c2727c31fc87

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (n : ℕ) (C C' : CompetingRiskPathData Ω n) (i : Fin n)
    (x : ℝ) (A : Set (ℝ × ℝ)) (w : Ω)
    (hT : ∀ t, C.total t w = C'.total t w) (hI : ∀ t, C.component i t w = C'.component i t w) :
    ComponentClaimPrePost n C i x A w ↔ ComponentClaimPrePost n C' i x A w := by
  have hY (t : ℝ≥0) : shifted C.total x t w = shifted C'.total x t w := by
    simp only [shifted,hT t]
  have hτ : tauMinus (shifted C.total x) 0 w = tauMinus (shifted C'.total x) 0 w := by
    simp only [tauMinus,hY]
  have hpreY (t : WithTop ℝ≥0) (v : ℝ) :
      IsPrePassageValue (shifted C.total x) t w v ↔ IsPrePassageValue (shifted C'.total x) t w v := by
    simp only [IsPrePassageValue,IsLeftLimit,hY]
  have hpreI (t : WithTop ℝ≥0) (v : ℝ) :
      IsPrePassageValue (C.component i) t w v ↔ IsPrePassageValue (C'.component i) t w v := by
    simp only [IsPrePassageValue,IsLeftLimit,hI]
  have hpost (t : WithTop ℝ≥0) : postPassageValue (shifted C.total x) t w =
      postPassageValue (shifted C'.total x) t w := by
    cases t <;> simp [postPassageValue,hY]
  have he (t : WithTop ℝ≥0) : preAtPassage (shifted C.total x) t w =
      preAtPassage (shifted C'.total x) t w := by
    simp only [preAtPassage,hpreY]
  simp only [ComponentClaimPrePost,RuinedByComponent,hτ,hpreY,hpreI,hpost,he,hI]
