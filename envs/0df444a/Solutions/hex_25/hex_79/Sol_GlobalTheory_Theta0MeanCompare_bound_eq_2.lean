-- Prove2me | solution 2 for GlobalTheory.Theta0MeanCompare.bound_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:09:08.432564+00:00
-- url     : https://prove2.me/submissions/8803afb6-52d5-48bc-a53b-1c2eece7c278

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke
theorem solution (D : D7) : SignedLogMeans.bound D = AbsoluteLogMeanBounds.kronBound D := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
