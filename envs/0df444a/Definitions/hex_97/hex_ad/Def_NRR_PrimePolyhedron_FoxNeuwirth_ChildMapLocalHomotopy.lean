-- Prove2me | Definitions.hex_97.hex_ad.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChildMapLocalHomotopy
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_ChildMapLocalHomotopy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:13:34.516707+00:00
-- url     : https://prove2.me/theorems/97adb0ee-2478-5998-9e31-46695a2905ac
-- title:
--   Child Map Local Homotopy
-- statement:
--   Definitions and structural lemmas for Child Map Local Homotopy, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp
import Theorems.hex_46.hex_6d.Thm_NRR_PrimeConfigurationModel_continuous_childTestMap

set_option autoImplicit true
namespace NRR
open Geometry
open scoped BigOperators
namespace FoxNeuwirthOrderComplex
namespace EquivariantCoordinateHomotopy
variable {p : Nat}
noncomputable def childFamilyMap
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real)))) :
    C((BodySpace K A × SignedInterval) × Realization p, Fin p → Real) where
  toFun z := (orderComplexModel hp).childTestMap hA phi (((z.1.1, z.2), z.1.2))
  continuous_toFun := by
    exact ((orderComplexModel hp).continuous_childTestMap hA phi).comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))
end EquivariantCoordinateHomotopy
end FoxNeuwirthOrderComplex
end NRR


