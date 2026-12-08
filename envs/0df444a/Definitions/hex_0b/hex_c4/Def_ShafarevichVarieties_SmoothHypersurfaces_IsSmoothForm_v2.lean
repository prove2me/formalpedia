-- Prove2me | Definitions.hex_0b.hex_c4.Def_ShafarevichVarieties_SmoothHypersurfaces_IsSmoothForm_v2
-- name    : ShafarevichVarieties_SmoothHypersurfaces_IsSmoothForm_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:49.108639+00:00
-- url     : https://prove2.me/theorems/0bc48c64-c1bf-5c0c-bc79-dc009dbce5cc
-- title:
--   Smooth homogeneous form
-- statement:
--   A predicate on a multivariate polynomial that over every field point, if it and all its partial derivatives vanish at a point then the point is zero.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:15

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces

def IsSmoothForm {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin n → k), eval₂ φ x F = 0 → (∀ i, eval₂ φ x (pderiv i F) = 0) → x = 0


