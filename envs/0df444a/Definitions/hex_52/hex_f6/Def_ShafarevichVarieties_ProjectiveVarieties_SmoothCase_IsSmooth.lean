-- Prove2me | Definitions.hex_52.hex_f6.Def_ShafarevichVarieties_ProjectiveVarieties_SmoothCase_IsSmooth
-- name    : ShafarevichVarieties_ProjectiveVarieties_SmoothCase_IsSmooth
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:04.952129+00:00
-- url     : https://prove2.me/theorems/52f67a92-6b7a-51ca-ac7e-a93ee65dfa74
-- title:
--   Smooth projective variety of given dimension
-- statement:
--   A structure on an ideal saying that over every field point it is integral and saturated prime with no linear forms, and smooth of the given dimension at all nonzero zeros in terms of tangent spaces.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:116

import Mathlib
import Definitions.hex_0a.hex_a8.Def_ShafarevichVarieties_ProjectiveVarieties_IsSaturated
import Definitions.hex_a1.hex_3d.Def_ShafarevichVarieties_ProjectiveVarieties_tangent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace ProjectiveVarieties.SmoothCase
variable {N : ℕ} {A : Type} [CommRing A]

structure IsSmooth (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ IsSaturated (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  smooth : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent I φ x


