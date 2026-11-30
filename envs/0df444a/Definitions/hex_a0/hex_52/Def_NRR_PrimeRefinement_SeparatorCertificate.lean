-- Prove2me | Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
-- name    : NRR_PrimeRefinement_SeparatorCertificate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:14:47.377869+00:00
-- url     : https://prove2.me/theorems/a052b719-007f-5c7d-ac33-94cdb8cdf502
-- title:
--   Separator Certificate
-- statement:
--   Definitions and structural lemmas for Separator Certificate, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/SeparatorCertificate.lean

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Definitions.hex_43.hex_a3.Def_NRR_Multivalued_Separator_Fibers
import Definitions.hex_d6.hex_97.Def_NRR_EMP_VariableBody_Partition
set_option autoImplicit true
namespace NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
structure PrimeRefinementSeparator
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) where
  /-- The separator in the parent-body/parameter cylinder. -/
  separator : TopBottomSeparator (BodySpace K A)
  /-- Every point of the separator lifts to a simultaneous child zero. -/
  lifts :
    ∀ C : BodySpace K A, ∀ y : SignedInterval,
      (C, y) ∈ separator.carrier →
        ∃ x : M.Point,
          ((C, x), y) ∈ M.allChildrenZeroSet hA φ
namespace PrimeRefinementSeparator
variable {M : PrimeConfigurationModel hp} {hA : 0 < A}
variable {φ : NiceMV (BodySpace K (A / (p : ℝ)))}
variable (S : PrimeRefinementSeparator (hp := hp) (K := K) (A := A)
  (M := M) (hA := hA) φ)
noncomputable def toNiceMV
    [Nonempty (BodySpace K A)] :
    NiceMV (BodySpace K A) :=
  S.separator.toNiceMV
end PrimeRefinementSeparator
end NRR


