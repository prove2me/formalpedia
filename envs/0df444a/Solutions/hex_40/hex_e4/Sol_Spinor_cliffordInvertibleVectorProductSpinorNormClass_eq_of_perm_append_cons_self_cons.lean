-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductSpinorNormClass_eq_of_perm_append_cons_self_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:58.319653+00:00
-- url     : https://prove2.me/submissions/95c3e9f1-6b50-4464-a62f-d89a689a4575

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_b6.hex_95.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_perm
import Theorems.hex_d0.hex_c0.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution
    (Q : QuadraticForm R M) {l' : List (InvertibleQuadraticVector Q)}
    (l₁ l₂ : List (InvertibleQuadraticVector Q)) (m : InvertibleQuadraticVector Q)
    (h : l'.Perm (l₁ ++ m :: m :: l₂)) :
    cliffordInvertibleVectorProductSpinorNormClass Q l' =
      cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂) := by
  calc
    cliffordInvertibleVectorProductSpinorNormClass Q l' =
        cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ m :: m :: l₂) := by
          exact cliffordInvertibleVectorProductSpinorNormClass_perm Q h
    _ = cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂) := by
          exact cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons Q l₁ l₂ m
end Spinor
