-- Prove2me | Definitions.hex_9f.hex_e9.Def_EffectiveFaltingsCosets_Corollaries_GeneratedCotangent_specialise
-- name    : EffectiveFaltingsCosets_Corollaries_GeneratedCotangent_specialise
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:04.492023+00:00
-- url     : https://prove2.me/theorems/9fe96528-a192-52bf-8534-1057e8c1047d
-- title:
--   Specialising a polynomial at a constant
-- statement:
--   Substitutes a constant $\theta$ for the extra variable of an integer polynomial, giving a polynomial over $k$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:94

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

def specialise {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q


