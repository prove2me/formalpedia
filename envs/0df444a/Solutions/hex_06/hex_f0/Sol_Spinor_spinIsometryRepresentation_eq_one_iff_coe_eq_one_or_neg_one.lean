-- Prove2me | solution 1 for Spinor.spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:36:13.739498+00:00
-- url     : https://prove2.me/submissions/a0f307e8-269b-426b-bef6-8f890f248f61

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
import Theorems.hex_89.hex_fc.Thm_Spinor_even_eq_algebraMap_of_commute
import Theorems.hex_13.hex_6c.Thm_Spinor_commute_of_spinIsometryRepresentation_eq_one
import Theorems.hex_d3.hex_86.Thm_Spinor_spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one_of_kernel_scalars


set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
namespace Spinor
theorem _root_.solution [FiniteDimensional K V]
    (hQ : Q.Nondegenerate) (x : spinGroup Q) :
    spinIsometryRepresentation (Q := Q) x = 1 ↔
      (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by
  refine spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one_of_kernel_scalars
    (Q := Q) ?_ x
  intro y hy
  exact even_eq_algebraMap_of_commute (Q := Q) hQ
    (ha := spinGroup.mem_even y.property)
    (hcomm := commute_of_spinIsometryRepresentation_eq_one (Q := Q) y hy)
end Spinor
