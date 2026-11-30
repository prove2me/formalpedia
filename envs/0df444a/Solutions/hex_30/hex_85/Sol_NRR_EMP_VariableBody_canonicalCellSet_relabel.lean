-- Prove2me | solution 1 for NRR.EMP.VariableBody.canonicalCellSet_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:27:57.755415+00:00
-- url     : https://prove2.me/submissions/774737a5-9818-478d-bf97-8161f2abb507

import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Theorems.hex_b1.hex_a1.Thm_NRR_EMP_VariableBody_normalizedWeight_relabel
import Theorems.hex_79.hex_ea.Thm_NRR_EMP_normalizedWeight_relabel
import Theorems.hex_b9.hex_71.Thm_NRR_PowerDiagram_bodyCellSet_relabel


set_option autoImplicit true
open NRR
open Geometry
variable {n p : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR
namespace EMP.VariableBody
theorem _root_.solution
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    EMP.VariableBody.cellSet hA C (Config.relabel σ s)
      (EMP.VariableBody.normalizedWeight hA hn C (Config.relabel σ s)) i =
    EMP.VariableBody.cellSet hA C s
      (EMP.VariableBody.normalizedWeight hA hn C s) (σ.symm i) := by
  unfold EMP.VariableBody.cellSet
  rw [EMP.VariableBody.normalizedWeight_relabel hA hn C s σ]
  exact PowerDiagram.bodyCellSet_relabel
    (EMP.VariableBody.solidBody hA C) σ s.pts
      (EMP.VariableBody.normalizedWeight hA hn C s) i
end EMP.VariableBody
end NRR
