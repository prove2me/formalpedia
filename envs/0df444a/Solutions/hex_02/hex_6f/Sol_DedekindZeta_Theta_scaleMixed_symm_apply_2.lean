-- Prove2me | solution 2 for DedekindZeta.Theta.scaleMixed_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:48.395777+00:00
-- url     : https://prove2.me/submissions/050e547c-1d59-455e-b432-d71f53b90b8c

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
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
