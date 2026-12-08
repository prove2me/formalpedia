-- Prove2me | Definitions.hex_d2.hex_03.Def_ShafarevichVarieties_ProjectiveVarieties_BirationalCase_IsFunctionField
-- name    : ShafarevichVarieties_ProjectiveVarieties_BirationalCase_IsFunctionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:13.356822+00:00
-- url     : https://prove2.me/theorems/d203eb7f-130c-5d36-b028-8f5c54a9debb
-- title:
--   Field with coordinates generating a function field
-- statement:
--   A predicate that a point of homogeneous coordinates in a field extension satisfies exactly the homogeneous polynomials of an ideal and that ratios of coordinates generate the field.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:135

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace ProjectiveVarieties.BirationalCase
variable {N : ℕ} {K : Type} [Field K]

def IsFunctionField (I : Ideal (MvPolynomial (Fin N) K)) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  (∀ (f : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) ∧
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤


