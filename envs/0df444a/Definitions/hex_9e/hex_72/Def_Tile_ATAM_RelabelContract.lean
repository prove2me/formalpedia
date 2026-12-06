-- Prove2me | Definitions.hex_9e.hex_72.Def_Tile_ATAM_RelabelContract
-- name    : Tile_ATAM_RelabelContract
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:10:59.227218+00:00
-- url     : https://prove2.me/theorems/9e723262-7da4-4246-8d80-c5dd8737450d
-- title:
--   Tile.ATAM.RelabelContract
-- statement:
--   Relabelling transport of gadget contracts.
--
--   Definition layer of module `Tile.ATAM.RelabelContract` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/RelabelContract.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2c.hex_40.Def_Tile_ATAM_SystemRelabeling
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace RelabelContract

open Geometry

section Ambient

universe u₁ u₂

variable {d : ℕ} {L : Type u₁} {M : Type u₂}

/-- Relabel one port; a blank port stays blank. -/
def relabelPort (f : L → M) (port : GluePort L) : GluePort M := port.map f

@[simp]
theorem relabelPort_none (f : L → M) : relabelPort f none = none := rfl

@[simp]
theorem relabelPort_some (f : L → M) (l : L) :
    relabelPort f (some l) = some (f l) := rfl

/-- Relabel one tile type, face by face. -/
def relabelTile (f : L → M) (t : TileType d (GluePort L)) :
    TileType d (GluePort M) := fun e => (t e).map f

@[simp]
theorem relabelTile_apply (f : L → M) (t : TileType d (GluePort L))
    (e : Direction d) : relabelTile f t e = (t e).map f := rfl

/-- Relabel one raw assembly, cell by cell.  Occupancy is untouched. -/
def relabelAssembly (f : L → M) (assembly : RawAssembly d (GluePort L)) :
    RawAssembly d (GluePort M) := fun p => (assembly p).map (relabelTile f)

end Ambient

section Law

universe u v

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}

variable [DecidableEq LabelA] [DecidableEq LabelB]

/-- The set of glue labels the inventory of `S` actually uses. -/
def usedSet (S : System d LabelA) : Set LabelA := {l | S.UsedLabel l}

@[simp]
theorem mem_usedSet {S : System d LabelA} {l : LabelA} :
    l ∈ usedSet S ↔ S.UsedLabel l := Iff.rfl

/-- **The relabelled law agrees with the source law on used-face tiles.**  This
is the `law_relabel` hypothesis of the contract layer, discharged for the
equal-labels glue physics from injectivity alone. -/
theorem bondStrength_relabelTile (S : System d LabelA) (G : GluePhysics LabelB)
    {f : LabelA → LabelB} (hinj : Set.InjOn f (usedSet S))
    (hstrength : ∀ l, S.UsedLabel l → G.strength (f l) = S.glue.strength l)
    {t u : TileType d (GluePort LabelA)} (ht : S.FacesUsed t)
    (hu : S.FacesUsed u) (e : Direction d) :
    bondStrength G.interactionLaw (relabelTile f t) (relabelTile f u) e =
      bondStrength S.glue.interactionLaw t u e := by
  change G.bond ((t e).map f) ((u e.opposite).map f) =
    S.glue.bond (t e) (u e.opposite)
  cases hte : t e with
  | none => simp
  | some a =>
      cases hue : u e.opposite with
      | none => simp
      | some b =>
          have hua : S.UsedLabel a := ht e a hte
          have hub : S.UsedLabel b := hu e.opposite b hue
          change G.bond (some (f a)) (some (f b)) = S.glue.bond (some a) (some b)
          by_cases hab : a = b
          · subst hab
            rw [GluePhysics.bond_same, GluePhysics.bond_same]
            exact hstrength a hua
          · have hne : f a ≠ f b := fun hc => hab (hinj hua hub hc)
            rw [GluePhysics.bond_mismatch G hne,
              GluePhysics.bond_mismatch S.glue hab]

end Law

section Bridge

universe u v

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}

variable [DecidableEq LabelA] [DecidableEq LabelB]

/-- An ambient map injective on the used labels is a checked used-glue map. -/
def usedGlueMap (S : System d LabelA) {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S)) : UsedGlueMap S LabelB where
  map := fun l _ => f l
  map_injective := by
    intro a ha b hb h
    exact hinj ha hb h

omit [DecidableEq LabelB] in
/-- On a used port the checked map is the ambient map. -/
theorem relabelPort_usedGlueMap {S : System d LabelA} {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S)) {port : GluePort LabelA}
    (hport : ∀ l, port = some l → S.UsedLabel l) :
    (usedGlueMap S hinj).relabelPort port = relabelPort f port := by
  cases port with
  | none => rfl
  | some l => exact UsedGlueMap.relabelPort_some_of_used _ (hport l rfl)

omit [DecidableEq LabelB] in
/-- On a used-face tile the checked map is the ambient map. -/
theorem relabelTile_usedGlueMap {S : System d LabelA} {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S)) {t : TileType d (GluePort LabelA)}
    (ht : S.FacesUsed t) :
    (usedGlueMap S hinj).relabelTile t = relabelTile f t :=
  funext fun e => relabelPort_usedGlueMap hinj fun _ h => ht e _ h

omit [DecidableEq LabelB] in
/-- On an inventory-legal assembly the checked map is the ambient map. -/
theorem relabelAssembly_usedGlueMap {S : System d LabelA} {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S))
    {assembly : RawAssembly d (GluePort LabelA)}
    (huses : UsesOnly S.tileSet assembly) :
    (usedGlueMap S hinj).relabelAssembly assembly = relabelAssembly f assembly := by
  funext p
  cases hcell : assembly p with
  | none =>
      rw [UsedGlueMap.relabelAssembly_apply_none _ hcell]
      change none = (assembly p).map _
      rw [hcell]; rfl
  | some t =>
      rw [UsedGlueMap.relabelAssembly_apply_some _ hcell,
        relabelTile_usedGlueMap hinj (S.facesUsed_of_usesOnly huses hcell)]
      change some (relabelTile f t) = (assembly p).map _
      rw [hcell]; rfl

/-- **The platform-facing constructor.**  A total label map, injective where
the inventory looks, with matching strengths, together with the four defining
equations of the target system, is exactly a `SystemRelabeling`. -/
def ofInjOn (S : System d LabelA) (T : System d LabelB) {f : LabelA → LabelB}
    (hinj : Set.InjOn f (usedSet S))
    (hstrength : ∀ l, S.UsedLabel l → T.glue.strength (f l) = S.glue.strength l)
    (htiles : T.tileSet = S.tileSet.image (relabelTile f))
    (hseed : T.seed = relabelAssembly f S.seed)
    (htemperature : T.temperature = S.temperature) : SystemRelabeling S T where
  toUsedGlueMap := usedGlueMap S hinj
  strength_eq := hstrength
  tileSet_eq := by
    rw [htiles]
    exact Finset.image_congr fun t ht =>
      (relabelTile_usedGlueMap hinj (S.facesUsed_of_mem_tileSet ht)).symm
  seed_eq := by
    rw [hseed]
    exact (relabelAssembly_usedGlueMap hinj S.seed_usesOnly).symm
  temperature_eq := htemperature

end Bridge

section Transport

universe u v

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v}

variable [DecidableEq LabelA] [DecidableEq LabelB]

variable {S : System d LabelA} {T : System d LabelB}

end Transport

section Platform

universe u v w

variable {d : ℕ} {LabelA : Type u} {LabelB : Type v} {LabelC : Type w}

variable [DecidableEq LabelA] [DecidableEq LabelB]

end Platform

end RelabelContract

end ATAM

end Tile


