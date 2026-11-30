-- Prove2me | solution 1 for Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_append_self_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:11.571138+00:00
-- url     : https://prove2.me/submissions/6decee95-1c03-4556-8726-0d314ced123c

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
import Theorems.hex_3f.hex_ba.Thm_Spinor_cliffordVectorProduct_nil
import Theorems.hex_c5.hex_91.Thm_Spinor_cliffordVectorProduct_cons
import Theorems.hex_fd.hex_d6.Thm_Spinor_cliffordVectorProduct_append
import Theorems.hex_bb.hex_14.Thm_Spinor_cliffordVectorProductNormScalar_nil
import Theorems.hex_55.hex_fc.Thm_Spinor_cliffordVectorProductNormScalar_cons
import Theorems.hex_52.hex_2f.Thm_Spinor_cliffordVectorProductNormScalar_append
import Theorems.hex_2f.hex_cc.Thm_Spinor_cliffordVectorProductNormScalar_reverse
import Theorems.hex_74.hex_f0.Thm_Spinor_coe_cliffordInvertibleVectorNormUnit
import Theorems.hex_cc.hex_9b.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_nil
import Theorems.hex_17.hex_aa.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_cons
import Theorems.hex_1f.hex_9e.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_append
import Theorems.hex_b4.hex_6f.Thm_Spinor_cliffordInvertibleVectorProductNormUnit_reverse
import Theorems.hex_b8.hex_8b.Thm_Spinor_coe_cliffordInvertibleVectorProductNormUnit
import Theorems.hex_74.hex_2c.Thm_Spinor_cliffordVectorProduct_map_invertibleQuadraticVector_val
import Theorems.hex_a9.hex_f0.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_nil
import Theorems.hex_8f.hex_6b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons
import Theorems.hex_9d.hex_1b.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append
import Theorems.hex_75.hex_69.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_reverse
import Theorems.hex_28.hex_8d.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_sq_eq_one
import Theorems.hex_b1.hex_7a.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
import Theorems.hex_d0.hex_c0.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons
import Theorems.hex_af.hex_99.Thm_Spinor_cliffordInvertibleVectorProductSpinorNormClass_append_self
attribute [local simp] Spinor.cliffordVectorProduct_nil
attribute [local simp] Spinor.cliffordVectorProduct_cons
attribute [local simp] Spinor.cliffordVectorProduct_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_nil
attribute [local simp] Spinor.cliffordVectorProductNormScalar_cons
attribute [local simp] Spinor.cliffordVectorProductNormScalar_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_reverse
attribute [local simp] Spinor.coe_cliffordInvertibleVectorNormUnit
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_nil
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductNormUnit_reverse
attribute [local simp] Spinor.coe_cliffordInvertibleVectorProductNormUnit
attribute [local simp] Spinor.cliffordVectorProduct_map_invertibleQuadraticVector_val
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_nil
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_reverse
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_cons_self_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_cons_self_cons
attribute [local simp] Spinor.cliffordInvertibleVectorProductSpinorNormClass_append_self

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution
    (Q : QuadraticForm R M) (l₁ l l₂ : List (InvertibleQuadraticVector Q)) :
    cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l ++ l ++ l₂) =
      cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂) := by
  calc
    cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l ++ l ++ l₂) =
        cliffordInvertibleVectorProductSpinorNormClass Q l₁ *
          (cliffordInvertibleVectorProductSpinorNormClass Q l *
            cliffordInvertibleVectorProductSpinorNormClass Q l) *
          cliffordInvertibleVectorProductSpinorNormClass Q l₂ := by
          simp [cliffordInvertibleVectorProductSpinorNormClass_append, mul_assoc]
    _ = cliffordInvertibleVectorProductSpinorNormClass Q l₁ *
          cliffordInvertibleVectorProductSpinorNormClass Q l₂ := by
          rw [show cliffordInvertibleVectorProductSpinorNormClass Q l *
              cliffordInvertibleVectorProductSpinorNormClass Q l = 1 by
            simpa [pow_two] using
              cliffordInvertibleVectorProductSpinorNormClass_sq_eq_one Q l]
          rw [mul_assoc]
          exact congrArg
            (fun x => cliffordInvertibleVectorProductSpinorNormClass Q l₁ * x)
            (one_mul (cliffordInvertibleVectorProductSpinorNormClass Q l₂))
    _ = cliffordInvertibleVectorProductSpinorNormClass Q (l₁ ++ l₂) := by
          rw [cliffordInvertibleVectorProductSpinorNormClass_append]
end Spinor
