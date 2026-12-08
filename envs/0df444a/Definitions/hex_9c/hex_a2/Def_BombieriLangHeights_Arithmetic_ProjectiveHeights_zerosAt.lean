-- Prove2me | Definitions.hex_9c.hex_a2.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_zerosAt
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_zerosAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:49.558607+00:00
-- url     : https://prove2.me/theorems/9ca278bb-cf97-5d25-9270-c784935d3833
-- title:
--   Zero set of a polynomial set
-- statement:
--   The set of nonzero tuples at which every polynomial in a given set vanishes.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:306

import Mathlib
import Definitions.hex_a1.hex_a0.Def_BombieriLangHeights_Arithmetic_Brody_value

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ProjectiveHeights
open MvPolynomial NumberField Module Height Brody

def zerosAt {M : ℕ} {R : Type} [CommRing R] (θ : R) (E : Set (MvPolynomial (Option (Fin (M + 1))) ℤ)) :
    Set (Fin (M + 1) → R) := {y | y ≠ 0 ∧ ∀ P ∈ E, value θ y P = 0}


