-- Prove2me | Definitions.hex_94.hex_6b.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMarginAffinePullback
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarOriginMarginAffinePullback
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T14:02:05.368175+00:00
-- url     : https://prove2.me/theorems/946bc2c7-c33e-50e9-9157-a40258fe2e12
-- title:
--   Stable Full Collar Origin Margin Affine Pullback
-- statement:
--   Definitions and structural lemmas for Stable Full Collar Origin Margin Affine Pullback, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableFullCollarOriginMarginAffinePullback.lean

import Definitions.hex_65.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarConstructionAffinePullback
set_option autoImplicit true
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismStableRelativeBoundary
namespace StableFullCollarOriginMarginAffinePullback
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open StableFullCollarOriginMargin
open StableFullCollarConstructionAffinePullback
variable {p : Nat}
noncomputable def fullCollarOriginMarginData_affinePullback
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) :
    FullCollarOriginMarginData hp H A₀ A₁ :=
  FullCollarOriginMarginData.ofFineFullCollarData
    (fineFullCollarData hp F₀ F₁ H A₀ A₁)
end StableFullCollarOriginMarginAffinePullback
end EquivariantPrismStableRelativeBoundary
end FoxNeuwirthOrderComplex
end NRR


