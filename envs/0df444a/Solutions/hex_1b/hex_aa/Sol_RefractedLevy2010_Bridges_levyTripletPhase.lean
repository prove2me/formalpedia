-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyTripletPhase
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:15:05.897299+00:00
-- url     : https://prove2.me/submissions/aaecfcfb-b4fb-4573-bfe2-69708f095479

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_3b.hex_77.Thm_RefractedLevy2010_Bridges_levyCharacteristicContinuity
import Theorems.hex_52.hex_48.Thm_RefractedLevy2010_Bridges_levyTripletPhaseLimit
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology
noncomputable section

theorem solution (T : LevyKhintchineTriple) (hneg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (hinf : (∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂T.levyMeasure) = ⊤) :
    Continuous (Kyprianou.Ch01.levyTripleExponent T) ∧
    Kyprianou.Ch01.levyTripleExponent T 0 = 0 ∧
    ∀ ξ > (0 : ℝ), Tendsto (fun t : ℝ =>
      ((t : ℂ)*Kyprianou.Ch01.levyTripleExponent T (ξ/t)).im) (𝓝[>] 0) atTop := by
  obtain ⟨hc,h0⟩ := RefractedLevy2010.Bridges.levyCharacteristicContinuity T
  exact ⟨hc,h0,RefractedLevy2010.Bridges.levyTripletPhaseLimit T hneg hinf⟩
