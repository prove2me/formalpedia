-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount.zero_isInterior_toSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:16.409149+00:00
-- url     : https://prove2.me/submissions/ed5e0075-476f-472e-8518-e2e9c000d462

import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Order.Support
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Theorems.hex_88.hex_fb.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_zero_barycentric_unique
import Theorems.hex_43.hex_23.Thm_NRR_FoxNeuwirthOrderComplex_ReferenceAffineOrbitCount_top_weight_pos_of_zero
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_e9.hex_14.Thm_NRR_EMP_VariableBody_WeightBox_ext
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_54.hex_83.Thm_NRR_NiceMV_ext
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.EMP.VariableBody.WeightBox.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] NRR.NiceMV.ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators Matrix
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
open MaximalFlagCode TopFlagSubdivision PrimeOrbitCycle
namespace NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
theorem _root_.solution
    (hp : Nat.Prime p) (z : Code p) (w : StandardSimplex (p - 1))
    (hzero : ∀ r, (referenceMap hp).value (toSimplex hp z) w r = 0) :
    StandardSimplex.IsInterior w := by
  have hwtop := top_weight_pos_of_zero hp z w hzero
  have horder : z.bottom = z.top := by
    apply Equiv.ext
    intro label
    exact strictOrder_eq_of_top_weight_pos hp z w hwtop hzero label
  have hremoval : z.removal = 1 := by
    apply Equiv.ext
    intro k
    exact removal_eq_identity_of_top_weight_pos hp z w hwtop hzero horder k
  obtain ⟨v, hvint, hvzero⟩ :=
    (hasInteriorZero_toSimplex_iff hp z).2 ⟨horder, hremoval⟩
  have hwv := zero_barycentric_unique hp (toSimplex hp z) w v hzero hvzero
  rw [hwv]
  exact hvint
end NRR.FoxNeuwirthOrderComplex.ReferenceAffineOrbitCount
