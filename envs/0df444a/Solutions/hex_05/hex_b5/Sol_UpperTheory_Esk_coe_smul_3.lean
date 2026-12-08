-- Prove2me | solution 3 for UpperTheory.Esk.coe_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:46.682853+00:00
-- url     : https://prove2.me/submissions/d2dd8b81-bcb2-49d0-baf9-78bca9cfa0c3

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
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
open UpperTheory UpperTheory.Esk
theorem solution (g : GL (Fin 2) ℝ) (z : P) : (g • z).1 = num g z.1 / den g z.1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold num; try unfold den; first | rfl | simp_all | ring | omega | grind | aesop)
