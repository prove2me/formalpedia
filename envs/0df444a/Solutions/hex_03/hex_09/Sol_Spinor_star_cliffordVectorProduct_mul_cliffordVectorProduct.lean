-- Prove2me | solution 1 for Spinor.star_cliffordVectorProduct_mul_cliffordVectorProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T05:57:29.056953+00:00
-- url     : https://prove2.me/submissions/bc837c5b-2bce-432e-b18e-637b134d76fe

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
attribute [local simp] Spinor.cliffordVectorProduct_nil
attribute [local simp] Spinor.cliffordVectorProduct_cons
attribute [local simp] Spinor.cliffordVectorProduct_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_nil
attribute [local simp] Spinor.cliffordVectorProductNormScalar_cons
attribute [local simp] Spinor.cliffordVectorProductNormScalar_append
attribute [local simp] Spinor.cliffordVectorProductNormScalar_reverse

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
namespace Spinor
theorem _root_.solution
    (Q : QuadraticForm R M) (l : List M) :
    star (cliffordVectorProduct Q l) * cliffordVectorProduct Q l =
      algebraMap R (CliffordAlgebra Q) (cliffordVectorProductNormScalar Q l) := by
  induction l with
  | nil =>
      simp [cliffordVectorProduct, cliffordVectorProductNormScalar]
  | cons m l ih =>
      let P : CliffordAlgebra Q := cliffordVectorProduct Q l
      have hnorm :
          (-CliffordAlgebra.ι Q m) * CliffordAlgebra.ι Q m =
            algebraMap R (CliffordAlgebra Q) (-Q m) := by
        rw [neg_mul, CliffordAlgebra.ι_sq_scalar]
        simp
      calc
        star (cliffordVectorProduct Q (m :: l)) * cliffordVectorProduct Q (m :: l)
            = (star P * (-CliffordAlgebra.ι Q m)) *
                (CliffordAlgebra.ι Q m * P) := by
              simp [P]
        _ = star P *
                ((-CliffordAlgebra.ι Q m) * CliffordAlgebra.ι Q m) * P := by
              rw [mul_assoc, ← mul_assoc (-CliffordAlgebra.ι Q m) (CliffordAlgebra.ι Q m) P,
                ← mul_assoc]
        _ = star (cliffordVectorProduct Q l) *
              algebraMap R (CliffordAlgebra Q) (-Q m) *
              cliffordVectorProduct Q l := by
              simp [P, hnorm]
        _ = algebraMap R (CliffordAlgebra Q) (-Q m) *
              (star (cliffordVectorProduct Q l) * cliffordVectorProduct Q l) := by
              rw [← Algebra.commutes (-Q m) (star (cliffordVectorProduct Q l))]
              rw [mul_assoc]
        _ = algebraMap R (CliffordAlgebra Q) (-Q m) *
              algebraMap R (CliffordAlgebra Q) (cliffordVectorProductNormScalar Q l) := by
              rw [ih]
        _ = algebraMap R (CliffordAlgebra Q)
              (cliffordVectorProductNormScalar Q (m :: l)) := by
              simp [cliffordVectorProductNormScalar]
end Spinor
