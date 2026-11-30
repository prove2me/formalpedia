-- Prove2me | solution 1 for NRR.EMP.VariableBody.normalizedWeight_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:39:40.507178+00:00
-- url     : https://prove2.me/submissions/10cd1c0d-8503-406f-8835-dd5ab930dffc

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Theorems.hex_39.hex_06.Thm_NRR_EMP_VariableBody_abs_weight_le
import Theorems.hex_a6.hex_be.Thm_NRR_EMP_VariableBody_normalizedWeight_isEqualArea
import Theorems.hex_ea.hex_85.Thm_NRR_EMP_VariableBody_normalizedWeight_normalized
import Theorems.hex_4f.hex_ca.Thm_NRR_EMP_normalizedWeight_isEqualArea
import Theorems.hex_4f.hex_53.Thm_NRR_EMP_normalizedWeight_normalized


set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n)
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (x : X) (i : Fin n) :
    |normalizedWeight hA hn C (sites x) i| ≤ weightBound K sites :=
  abs_weight_le sites hA hn
    ⟨normalizedWeight_isEqualArea hA hn C (sites x),
      normalizedWeight_normalized hA hn C (sites x)⟩ i
end NRR.EMP.VariableBody
