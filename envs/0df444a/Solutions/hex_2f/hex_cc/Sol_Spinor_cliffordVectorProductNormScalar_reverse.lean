-- Prove2me | solution 1 for Spinor.cliffordVectorProductNormScalar_reverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:01.698131+00:00
-- url     : https://prove2.me/submissions/abe43326-a14f-4d75-bb38-79bf43b71f41

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_e9.hex_29.Thm_Spinor_cliffordVectorProductNormScalar_perm

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M) (l : List M) :
    cliffordVectorProductNormScalar Q l.reverse = cliffordVectorProductNormScalar Q l :=
  cliffordVectorProductNormScalar_perm Q l.reverse_perm
end Spinor
