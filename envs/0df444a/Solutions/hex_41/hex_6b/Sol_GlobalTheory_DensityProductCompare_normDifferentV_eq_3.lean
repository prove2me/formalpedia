-- Prove2me | solution 3 for GlobalTheory.DensityProductCompare.normDifferentV_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:57:59.753053+00:00
-- url     : https://prove2.me/submissions/e4d51fc2-8816-49f1-a21a-79819f50d4a5

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DensityProductCompare
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable (F : Type) [Field F] [NumberField F]
theorem solution : IndefiniteRowSideFullHecke.LocalDualIndex.normDifferentV F = IndefiniteRowSideFullHecke.LocalAdditiveCharacterDual.normDiffV F := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold IndefiniteRowSideFullHecke.LocalDualIndex.normDifferentV; try unfold IndefiniteRowSideFullHecke.LocalAdditiveCharacterDual.normDiffV; first | rfl | ring | abel | norm_num | simp_all | grind)
