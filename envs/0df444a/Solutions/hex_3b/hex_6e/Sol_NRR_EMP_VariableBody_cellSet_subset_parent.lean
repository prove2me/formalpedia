-- Prove2me | solution 1 for NRR.EMP.VariableBody.cellSet_subset_parent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:34:20.417135+00:00
-- url     : https://prove2.me/submissions/1e64ba21-3ddf-4288-9713-bf2c7c30f182

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Theorems.hex_d1.hex_38.Thm_NRR_EMP_VariableBody_cellSet_subset_body
import Theorems.hex_f1.hex_db.Thm_NRR_ConvexSubbody_subset_parent


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
namespace NRR.EMP.VariableBody
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    cellSet hA C s w i ⊆ (K : Set Plane) :=
  (cellSet_subset_body hA C s w i).trans C.body.subset_parent
end NRR.EMP.VariableBody
