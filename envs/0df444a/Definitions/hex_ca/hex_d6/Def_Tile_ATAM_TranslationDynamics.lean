-- Prove2me | Definitions.hex_ca.hex_d6.Def_Tile_ATAM_TranslationDynamics
-- name    : Tile_ATAM_TranslationDynamics
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:30:26.091799+00:00
-- url     : https://prove2.me/theorems/cad6221d-e626-49d1-8f2f-199ad514cc62
-- title:
--   Tile.ATAM.TranslationDynamics
-- statement:
--   Translation covariance of aTAM states.
--
--   Definition layer of module `Tile.ATAM.TranslationDynamics` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/TranslationDynamics.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_19.hex_bf.Def_Tile_ATAM_Binding_part3
import Definitions.hex_64.hex_e8.Def_Tile_Geometry_Face_part3
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Tile

namespace Configuration

/-- Translating a configuration and then translating by the inverse vector
returns the original configuration. -/
@[simp]
theorem translate_neg {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    (c.translate v).translate (-v) = c := by
  funext p
  simp [translate]

/-- A cell belongs to the translated support exactly when its source cell is
occupied. -/
theorem mem_support_translate_iff {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α)
    (p : Geometry.Position d) :
    Geometry.Position.translate v p ∈ (c.translate v).support ↔
      p ∈ c.support := by
  change c.translate v (Geometry.Position.translate v p) ≠ none ↔
    c p ≠ none
  rw [translate_apply]

/-- The support of a translated configuration is the image of its support. -/
theorem support_translate {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    (c.translate v).support =
      Geometry.Position.translate v '' c.support := by
  ext p
  constructor
  · intro hp
    refine ⟨Geometry.Position.translate (-v) p, ?_, ?_⟩
    · apply (mem_support_translate_iff v c
        (Geometry.Position.translate (-v) p)).mp
      simpa using hp
    · simp
  · rintro ⟨source, hsource, rfl⟩
    exact (mem_support_translate_iff v c source).mpr hsource

/-- Translation preserves and reflects finite support. -/
theorem finite_support_translate_iff {d : ℕ} {α : Type*}
    (v : Geometry.Position d)
    (c : Configuration (Geometry.Position d) α) :
    (c.translate v).support.Finite ↔ c.support.Finite := by
  constructor
  · intro hfinite
    have himage :
        (Geometry.Position.translate (-v) ''
          (c.translate v).support).Finite :=
      hfinite.image (Geometry.Position.translate (-v))
    rw [← support_translate (-v) (c.translate v)] at himage
    simpa using himage
  · intro hfinite
    rw [support_translate]
    exact hfinite.image (Geometry.Position.translate v)

end Configuration

namespace ATAM

namespace TranslationDynamics

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Translation changes positions but not tile values, so inventory use is
unchanged. -/
theorem usesOnly_translate_iff
    (v : Position d)
    (inventory : Finset (TileType d (GluePort Label)))
    (assembly : RawAssembly d (GluePort Label)) :
    UsesOnly inventory (assembly.translate v) ↔
      UsesOnly inventory assembly := by
  constructor
  · intro h p tile hp
    have htranslated :
        assembly.translate v (Position.translate v p) = some tile := by
      rw [Configuration.translate_apply]
      exact hp
    exact h _ _ htranslated
  · intro h p tile hp
    change assembly (p - v) = some tile at hp
    exact h _ _ hp

/-- Translate every vertex and edge of a connected assembly. -/
theorem isAssembly_translate {α : Type*}
    (v : Position d)
    {assembly : Configuration (Position d) α}
    (hassembly : IsAssembly assembly) :
    IsAssembly (assembly.translate v) := by
  constructor
  · rcases hassembly.nonempty with ⟨p, hp⟩
    exact ⟨Position.translate v p,
      (Configuration.mem_support_translate_iff v assembly p).mpr hp⟩
  · intro x hx y hy
    let sourceX := Position.translate (-v) x
    let sourceY := Position.translate (-v) y
    have hxSource : sourceX ∈ assembly.support := by
      apply (Configuration.mem_support_translate_iff v assembly sourceX).mp
      simpa [sourceX] using hx
    have hySource : sourceY ∈ assembly.support := by
      apply (Configuration.mem_support_translate_iff v assembly sourceY).mp
      simpa [sourceY] using hy
    have hpath := hassembly.connected hxSource hySource
    have hlift : ∀ {a b : Position d},
        Relation.ReflTransGen
            (Geometry.RestrictedEdge Geometry.Adjacent assembly.support) a b →
          Relation.ReflTransGen
            (Geometry.RestrictedEdge Geometry.Adjacent
              (assembly.translate v).support)
            (Position.translate v a) (Position.translate v b) := by
      intro a b path
      apply path.lift (Position.translate v)
      intro first second edge
      exact ⟨
        (Configuration.mem_support_translate_iff v assembly first).mpr edge.1,
        (Configuration.mem_support_translate_iff v assembly second).mpr
          edge.2.1,
        Geometry.Adjacent.translate v edge.2.2⟩
    simpa [sourceX, sourceY] using hlift hpath

/-- Translation preserves and reflects nonempty grid connectivity. -/
theorem isAssembly_translate_iff {α : Type*}
    (v : Position d) (assembly : Configuration (Position d) α) :
    IsAssembly (assembly.translate v) ↔ IsAssembly assembly := by
  constructor
  · intro htranslated
    have hback := isAssembly_translate (-v) htranslated
    simpa using hback
  · exact isAssembly_translate v

/-- Every weighted cut certificate translates with the same total strength. -/
theorem stable_translate {PortState : Type*}
    (v : Position d) (law : Model.InteractionLaw PortState)
    {temperature : ℕ} {assembly : RawAssembly d PortState}
    (hstable : Stable temperature law assembly) :
    Stable temperature law (assembly.translate v) := by
  intro translatedSide translatedCut
  let sourceSide : Geometry.Window d :=
    fun p => translatedSide (Position.translate v p)
  have sourceCut : NontrivialCut assembly sourceSide := by
    rcases translatedCut with
      ⟨⟨falseCell, hfalseCell, hfalse⟩,
        ⟨trueCell, htrueCell, htrue⟩⟩
    refine ⟨
      ⟨Position.translate (-v) falseCell, ?_, ?_⟩,
      ⟨Position.translate (-v) trueCell, ?_, ?_⟩⟩
    · apply (Configuration.mem_support_translate_iff v assembly
        (Position.translate (-v) falseCell)).mp
      simpa using hfalseCell
    · simpa [sourceSide] using hfalse
    · apply (Configuration.mem_support_translate_iff v assembly
        (Position.translate (-v) trueCell)).mp
      simpa using htrueCell
    · simpa [sourceSide] using htrue
  rcases hstable sourceSide sourceCut with
    ⟨sourceFaces, hsourceFaces, hweight⟩
  refine ⟨sourceFaces.image (Geometry.Face.translate v), ?_, ?_⟩
  · intro translatedFace htranslatedFace
    rcases Finset.mem_image.mp htranslatedFace with
      ⟨sourceFace, hsourceFace, rfl⟩
    rcases hsourceFaces sourceFace hsourceFace with
      ⟨hfalse, htrue, hpositive⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [sourceSide] using hfalse
    · simpa [sourceSide, Geometry.Face.translate_neighbor] using htrue
    · unfold PositiveBond at hpositive ⊢
      simpa only [faceStrength_translate] using hpositive
  · calc
      temperature ≤
          ∑ face ∈ sourceFaces, faceStrength law assembly face := hweight
      _ = ∑ face ∈ sourceFaces.image (Geometry.Face.translate v),
          faceStrength law (assembly.translate v) face := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro face hface
          exact (faceStrength_translate law assembly v face).symm
        · exact (Geometry.Face.translate_injective v).injOn

/-- Weighted-cut stability is exactly invariant under translation. -/
theorem stable_translate_iff {PortState : Type*}
    (v : Position d) (temperature : ℕ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) :
    Stable temperature law (assembly.translate v) ↔
      Stable temperature law assembly := by
  constructor
  · intro htranslated
    have hback := stable_translate (-v) law htranslated
    simpa using hback
  · exact stable_translate v law

/-- Translate the seed of a system while retaining its glues, inventory, and
temperature. -/
def translateSystem
    (v : Position d) (S : System d Label) : System d Label where
  glue := S.glue
  tileSet := S.tileSet
  seed := S.seed.translate v
  temperature := S.temperature
  temperature_pos := S.temperature_pos
  seed_finite :=
    (Configuration.finite_support_translate_iff v S.seed).mpr S.seed_finite
  seed_isAssembly := isAssembly_translate v S.seed_isAssembly
  seed_usesOnly :=
    (usesOnly_translate_iff v S.tileSet S.seed).mpr S.seed_usesOnly
  seed_stable := stable_translate v S.glue.interactionLaw S.seed_stable

/-- Translation leaves the glue physics unchanged. -/
@[simp]
theorem translateSystem_glue (v : Position d) (S : System d Label) :
    (translateSystem v S).glue = S.glue := rfl

/-- Translation leaves the tile inventory unchanged. -/
@[simp]
theorem translateSystem_tileSet (v : Position d) (S : System d Label) :
    (translateSystem v S).tileSet = S.tileSet := rfl

/-- The translated system has the translated seed. -/
@[simp]
theorem translateSystem_seed (v : Position d) (S : System d Label) :
    (translateSystem v S).seed = S.seed.translate v := rfl

/-- Translation leaves the temperature unchanged. -/
@[simp]
theorem translateSystem_temperature (v : Position d) (S : System d Label) :
    (translateSystem v S).temperature = S.temperature := rfl

/-- Common translation preserves and reflects legality for the translated
system. -/
theorem isLegalAssembly_translate_iff
    (v : Position d) (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) :
    (translateSystem v S).IsLegalAssembly (assembly.translate v) ↔
      S.IsLegalAssembly assembly := by
  simp only [System.IsLegalAssembly, translateSystem_tileSet,
    translateSystem_temperature, translateSystem_glue]
  rw [usesOnly_translate_iff, isAssembly_translate_iff,
    stable_translate_iff]

/-- Translate a legal state into the correspondingly translated system. -/
def translateState
    (v : Position d) (S : System d Label) (state : S.State) :
    (translateSystem v S).State :=
  ⟨state.1.translate v,
    (isLegalAssembly_translate_iff v S state.1).mpr state.2⟩

end TranslationDynamics

end ATAM

end Tile


