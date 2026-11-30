-- Prove2me | solution 1 for NRR.EMP.powerPartitionPerimeterVec_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:37:40.281127+00:00
-- url     : https://prove2.me/submissions/d3c12e17-320f-465d-9359-93ffe71d8500

import Mathlib
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
import Theorems.hex_b9.hex_71.Thm_NRR_PowerDiagram_bodyCellSet_relabel
import Theorems.hex_79.hex_ea.Thm_NRR_EMP_normalizedWeight_relabel
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
import Theorems.hex_33.hex_54.Thm_NRR_EMP_powerPartition_piece_carrier
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_d0.hex_34.Thm_NRR_Geometry_ConvexBody_perimeter_def
import Theorems.hex_14.hex_56.Thm_NRR_Geometry_planarPerimeter_congr
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.EMP.NormalizedWeightSpace.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local ext] SphereOddDegree.RP.hom_ext



set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (hn : 0 < n) (hK : 0 < K.area)
    (σ : Equiv.Perm (Fin n)) (s : Config n) :
    EMP.powerPartitionPerimeterVec K (Config.relabel σ s) hn hK
      = fun i => EMP.powerPartitionPerimeterVec K s hn hK (σ.symm i) := by
  ext i
  unfold EMP.powerPartitionPerimeterVec ConvexPartition.perimeterVec
  rw [NRR.Geometry.ConvexBody.perimeter_def]
  apply NRR.Geometry.planarPerimeter_congr
  rw [EMP.powerPartition_piece_carrier, EMP.powerPartition_piece_carrier,
    EMP.normalizedWeight_relabel K hn σ s]
  exact PowerDiagram.bodyCellSet_relabel K σ s.pts
    (EMP.normalizedWeight K s.pts hn s.injective_pts) i
end EMP
end NRR
