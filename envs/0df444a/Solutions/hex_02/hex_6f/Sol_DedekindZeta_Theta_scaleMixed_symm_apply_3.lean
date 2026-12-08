-- Prove2me | solution 3 for DedekindZeta.Theta.scaleMixed_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:25.804562+00:00
-- url     : https://prove2.me/submissions/3f509cc9-fc49-4db8-8b00-afe8a300a325

import Mathlib
import Definitions.hex_09.hex_26.Def_DedekindZeta_PoissonSummation
import Definitions.hex_18.hex_7e.Def_DedekindZeta_Theta
set_option autoImplicit true
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Real nonZeroDivisors Classical FourierTransform RealInnerProductSpace ContDiff
open DedekindZeta DedekindZeta.Theta
variable (K : Type*) [Field K] [NumberField K]
noncomputable section
theorem solution (x : mixedSpace K) :
    (scaleMixed K).symm x = (x.1, (Real.sqrt 2)⁻¹ • x.2) := by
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
  | (try unfold scaleMixed; try unfold symm; try unfold Real.sqrt; first | rfl | simp_all | ring | omega | grind | aesop)
