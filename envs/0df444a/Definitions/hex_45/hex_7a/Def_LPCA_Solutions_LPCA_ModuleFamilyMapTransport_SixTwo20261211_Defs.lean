-- Prove2me | Definitions.hex_45.hex_7a.Def_LPCA_Solutions_LPCA_ModuleFamilyMapTransport_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_ModuleFamilyMapTransport_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:48:03.58782+00:00
-- url     : https://prove2.me/theorems/457a8ece-27db-5cca-8a53-35489aab7bdf
-- title:
--   Module Family Map Transport — Theorem 6.2 development
-- statement:
--   Selected constructions and results for module family map transport, part of the development underlying the coordinate-prime structure theorem (Theorem 6.2). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   Support transport for a family of module morphisms into one fixed
--   module. The statement remains in ModuleCat until a separate evaluation.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_ModuleFamilyMapTransport.lean, selected declarations in lines 11–20; source SHA-256 7c5deb8ebd2ba8e20d2642ebf58b2f7cada3240f023258c013202326c355533c; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic
import Definitions.hex_1b.hex_4d.Def_LPCA_Solutions_LPCA_ModuleFamilyCast_SixTwo20261211_Defs

set_option autoImplicit false

namespace LPCA

open CategoryTheory

universe u

/-- Support transport for a family of module morphisms into one fixed
module. The statement remains in ModuleCat until a separate evaluation. -/
theorem moduleIndexedSubtypeHom_cast_transport (R : Type u) [Ring R]
    (I : Type u) (p : I → Prop) (D : I → ModuleCat.{u} R) (N : ModuleCat.{u} R)
    (i : Subtype p) (F : ∀ j : Subtype p, i.1 = j.1 → (D j.1 ⟶ N))
    (j : Subtype p) (h : i.1 = j.1) :
    F i rfl = moduleFamilyCast R I D h ≫ F j h := by
  have hij : i = j := Subtype.ext h
  subst j
  simp only [moduleFamilyCast, eqToIso_refl, Iso.refl_hom, Category.id_comp]

end LPCA


