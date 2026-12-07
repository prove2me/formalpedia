-- Prove2me | solution 2 for Formalism.DivisionValues.OperatorNormFrames.filter_last
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:28.961082+00:00
-- url     : https://prove2.me/submissions/f1240152-ebae-484f-981e-b896014b1712

import Mathlib
import Definitions.hex_a5.hex_f9.Def_Formalism_QuotientMetricDivisors_HeightBoundExactNorms
import Definitions.hex_e2.hex_bc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionThirdStepMean
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_dd.hex_66.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DescendedNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.DivisionValues
open OperatorNormFrames
open Formalism.DivisionValues.OperatorNormFrames
theorem solution {m : ℕ} :
    Finset.univ.filter (fun i : Fin m => i.castSucc < Fin.last m) = Finset.univ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
