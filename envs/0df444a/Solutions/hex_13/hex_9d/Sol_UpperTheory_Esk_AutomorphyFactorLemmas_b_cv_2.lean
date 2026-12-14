-- Prove2me | solution 2 for UpperTheory.Esk.AutomorphyFactorLemmas.b_cv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:25:05.677657+00:00
-- url     : https://prove2.me/submissions/0a7d29d0-9c9d-420a-b6b1-a7e7711ff7a4

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_87.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_BNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.AutomorphyFactorLemmas
open UpperTheory.Esk
theorem solution : Continuous (fun z : P => z.1) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
