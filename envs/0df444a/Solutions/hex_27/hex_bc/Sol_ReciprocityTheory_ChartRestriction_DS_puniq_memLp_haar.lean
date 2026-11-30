-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.puniq_memLp_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:17:49.54758+00:00
-- url     : https://prove2.me/submissions/bd66935c-3fe1-41c0-8d31-02fc686e81a6

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_12.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PuniqSmoothAddSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ContDiff NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {X : Type*} [NormedAddCommGroup X]
    (F : Matrix (Fin n) (Fin n) ℂ → X)
    (hF : MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε))
    (μ : Measure (S7.UJ ε)) (hμ : μ.IsHaarMeasure) : MemLp (fun g : S7.UJ ε => F (S7.toM g)) 2 μ := by
  have hF' : MemLp (fun g : S7.UJ ε => F (S7.toM g)) 2 (Measure.haar : Measure (S7.UJ ε)) := hF
  rw [MeasureTheory.Measure.isMulLeftInvariant_eq_smul μ (Measure.haar : Measure (S7.UJ ε))]
  exact hF'.smul_measure ENNReal.coe_ne_top
end ReciprocityTheory.ChartRestriction.DS
