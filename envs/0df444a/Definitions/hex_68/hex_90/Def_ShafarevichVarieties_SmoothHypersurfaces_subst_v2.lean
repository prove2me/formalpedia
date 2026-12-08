-- Prove2me | Definitions.hex_68.hex_90.Def_ShafarevichVarieties_SmoothHypersurfaces_subst_v2
-- name    : ShafarevichVarieties_SmoothHypersurfaces_subst_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:09.029543+00:00
-- url     : https://prove2.me/theorems/68906c8d-e9e4-54c8-b426-56c982cb75c6
-- title:
--   Linear substitution of variables
-- statement:
--   Substitutes each variable of a polynomial by a linear combination given by the rows of a matrix.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:18

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces

def subst {A : Type} [CommRing A] {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) A := aeval (fun i => ∑ j, C (g i j) * X j) F


