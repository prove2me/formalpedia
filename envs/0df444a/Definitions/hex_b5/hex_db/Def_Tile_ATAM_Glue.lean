-- Prove2me | Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue
-- name    : Tile_ATAM_Glue
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:09:41.254544+00:00
-- url     : https://prove2.me/theorems/b5db6556-dbf3-4ba0-bb91-165b8d0d0541
-- title:
--   Tile.ATAM.Glue
-- statement:
--   Standard aTAM glue physics.
--
--   Definition layer of module `Tile.ATAM.Glue` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Glue.lean

import Definitions.hex_df.hex_37.Def_Tile_Model_Interaction

namespace Tile

namespace ATAM

/-- A glue identity has a fixed strength throughout one tile system. -/
structure GluePhysics (Label : Type*) where
  strength : Label → ℕ

/-- A standard aTAM face is either blank or carries one glue identity. -/
abbrev GluePort (Label : Type*) := Option Label

namespace GluePhysics

/-- Strength contributed by two standard aTAM ports. -/
def bond {Label : Type*} [DecidableEq Label] (G : GluePhysics Label) :
    GluePort Label → GluePort Label → ℕ
  | some a, some b => if a = b then G.strength a else 0
  | _, _ => 0

@[simp]
theorem bond_none_left {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (b : GluePort Label) : G.bond none b = 0 := by
  cases b <;> rfl

@[simp]
theorem bond_none_right {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a : GluePort Label) : G.bond a none = 0 := by
  cases a <;> rfl

@[simp]
theorem bond_same {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a : Label) :
    G.bond (some a) (some a) = G.strength a := by
  simp [bond]

/-- Standard glue interaction is symmetric. -/
theorem bond_symmetric {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) (a b : GluePort Label) :
    G.bond a b = G.bond b a := by
  cases a with
  | none => simp
  | some a =>
      cases b with
      | none => simp
      | some b =>
          by_cases h : a = b
          · subst b
            simp
          · simp [bond, h, Ne.symm h]

/-- The generic symmetric interaction law induced by standard aTAM glues. -/
def interactionLaw {Label : Type*} [DecidableEq Label]
    (G : GluePhysics Label) : Model.InteractionLaw (GluePort Label) where
  strength := G.bond
  symmetric := G.bond_symmetric

end GluePhysics

end ATAM

end Tile


