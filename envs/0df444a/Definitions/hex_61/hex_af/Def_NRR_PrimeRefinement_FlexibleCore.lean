-- Prove2me | Definitions.hex_61.hex_af.Def_NRR_PrimeRefinement_FlexibleCore
-- name    : NRR_PrimeRefinement_FlexibleCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:15:20.226254+00:00
-- url     : https://prove2.me/theorems/61afb4f2-9842-5383-ac8e-b2f9d1960a17
-- title:
--   Flexible Core
-- statement:
--   Definitions and structural lemmas for Flexible Core, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/FlexibleCore.lean

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
set_option autoImplicit true
namespace NRR
open Geometry
variable {p : Nat}
variable {K : Geometry.ConvexBody Plane} {A : Real}
structure FlexiblePrimeRefinementStep
    (hp : Nat.Prime p)
    (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real)))) where
  model : PrimeConfigurationModel hp
  certificate : PrimeRefinementSeparator model hA phi
def FlexiblePrimeRefinementTheorem : Prop :=
  ∀ (p : Nat) (hp : Nat.Prime p)
    (K : Geometry.ConvexBody Plane) (A : Real) (hA : 0 < A)
    [Nonempty (BodySpace K A)]
    (phi : NiceMV (BodySpace K (A / (p : Real)))),
      Nonempty (FlexiblePrimeRefinementStep hp hA phi)
namespace FlexiblePrimeRefinementTheorem
end FlexiblePrimeRefinementTheorem
end NRR


