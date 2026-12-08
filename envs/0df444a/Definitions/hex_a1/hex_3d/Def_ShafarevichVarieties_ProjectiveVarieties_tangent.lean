-- Prove2me | Definitions.hex_a1.hex_3d.Def_ShafarevichVarieties_ProjectiveVarieties_tangent
-- name    : ShafarevichVarieties_ProjectiveVarieties_tangent
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:17.069495+00:00
-- url     : https://prove2.me/theorems/a13d57ac-99f7-5a5f-a6a2-595a603a3fda
-- title:
--   Tangent space at a point
-- statement:
--   The set of vectors killed by the Jacobian of every polynomial in the ideal, evaluated at a point of a field.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:98

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
namespace ProjectiveVarieties
variable {N : ℕ} {A : Type} [CommRing A]

def tangent (I : Ideal (MvPolynomial (Fin N) A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Set (Fin N → k) :=
  {w | ∀ f ∈ I, ∑ i, eval₂ φ x (pderiv i f) * w i = 0}


