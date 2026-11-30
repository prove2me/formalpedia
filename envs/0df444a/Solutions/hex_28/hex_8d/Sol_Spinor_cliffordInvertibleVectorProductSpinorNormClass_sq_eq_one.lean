-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductSpinorNormClass_sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:56:21.36403+00:00
-- url     : https://prove2.me/submissions/445f5d6a-6a65-4575-bb27-907478f22e43

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_b0.hex_c5.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_sq_spinorNormClass_eq_one

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution
    (Q : QuadraticForm R M) (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q l ^ 2 = 1 := by
  let u := cliffordInvertibleVectorProductNormUnit Q l
  change ((u : Rˣ) :
      Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) ^ 2 = 1
  change ((u ^ 2 : Rˣ) :
      Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2)) = 1
  exact cliffordInvertibleVectorProductNormUnit_sq_spinorNormClass_eq_one Q l
end Spinor
