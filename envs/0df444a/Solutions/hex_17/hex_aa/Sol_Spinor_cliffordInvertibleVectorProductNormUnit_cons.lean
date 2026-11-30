-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductNormUnit_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:54:59.555375+00:00
-- url     : https://prove2.me/submissions/15c059fa-42fd-4d2d-bab9-3f05a98cf94e

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) (l : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductNormUnit Q (m :: l) =
      cliffordInvertibleVectorNormUnit Q m *
        cliffordInvertibleVectorProductNormUnit Q l := rfl
end Spinor
