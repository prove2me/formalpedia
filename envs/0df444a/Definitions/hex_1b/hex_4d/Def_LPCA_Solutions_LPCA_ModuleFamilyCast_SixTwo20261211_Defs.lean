-- Prove2me | Definitions.hex_1b.hex_4d.Def_LPCA_Solutions_LPCA_ModuleFamilyCast_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_ModuleFamilyCast_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:47:43.265194+00:00
-- url     : https://prove2.me/theorems/1b4dfb9c-1b73-5686-a069-36708af55d51
-- title:
--   Module Family Cast — Theorem 6.2 development
-- statement:
--   Selected constructions and results for module family cast, part of the development underlying the coordinate-prime structure theorem (Theorem 6.2). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   A typed name for the canonical equality-induced map of a module family.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_ModuleFamilyCast.lean, selected declarations in lines 11–14; source SHA-256 cf6d22fd52bcaea11fc84d41d9d73b9e61b19e3983f712ab7f68fe317d39b7ac; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic

set_option autoImplicit false

namespace LPCA

open CategoryTheory

universe u

/-- A typed name for the canonical equality-induced map of a module family. -/
def moduleFamilyCast (R : Type u) [Ring R] (I : Type u) (D : I → ModuleCat.{u} R)
    {i j : I} (h : i = j) : D i ⟶ D j :=
  (eqToIso (congrArg D h)).hom





end LPCA


