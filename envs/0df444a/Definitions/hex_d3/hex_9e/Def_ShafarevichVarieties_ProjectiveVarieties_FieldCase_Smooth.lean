-- Prove2me | Definitions.hex_d3.hex_9e.Def_ShafarevichVarieties_ProjectiveVarieties_FieldCase_Smooth
-- name    : ShafarevichVarieties_ProjectiveVarieties_FieldCase_Smooth
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:59.47936+00:00
-- url     : https://prove2.me/theorems/d39e9c4e-30e4-5b95-bbe8-609deb03a497
-- title:
--   Smoothness of an ideal over a field
-- statement:
--   A predicate that over every field point, at each nonzero zero of the ideal there are independent vectors spanning the tangent space of the given dimension plus one.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:155

import Mathlib
import Definitions.hex_a1.hex_3d.Def_ShafarevichVarieties_ProjectiveVarieties_tangent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace ProjectiveVarieties.FieldCase
variable {N : ℕ}

def Smooth {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent I φ x


