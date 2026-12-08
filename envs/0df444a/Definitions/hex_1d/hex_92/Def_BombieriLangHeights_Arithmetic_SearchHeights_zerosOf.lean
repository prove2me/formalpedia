-- Prove2me | Definitions.hex_1d.hex_92.Def_BombieriLangHeights_Arithmetic_SearchHeights_zerosOf
-- name    : BombieriLangHeights_Arithmetic_SearchHeights_zerosOf
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:52.758806+00:00
-- url     : https://prove2.me/theorems/1d926b58-9fed-5127-9fc5-e0c560653413
-- title:
--   Zero set of search procedures
-- statement:
--   The set of points $y$ in $R^N$ such that every procedure in a list vanishes when evaluated on $\theta$ followed by the coordinates of $y$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:399

import Mathlib
import Definitions.hex_3c.hex_d0.Def_BombieriLangHeights_Arithmetic_VojtaInequality_SchemeSetting_SearchProcedure_val

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace Arithmetic.SearchHeights
open NumberField Module Height VojtaInequality.SchemeSetting

def zerosOf {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List SearchProcedure) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}


