-- Prove2me | Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
-- name    : Tile_ATAM_System
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:24:48.248373+00:00
-- url     : https://prove2.me/theorems/8a66e28a-a17b-49dc-bef7-71efa59ff676
-- title:
--   Tile.ATAM.System
-- statement:
--   Standard abstract Tile Assembly Systems.
--
--   Definition layer of module `Tile.ATAM.System` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/System.lean

import Definitions.hex_9f.hex_fa.Def_Tile_ATAM_OneCell
import Definitions.hex_fe.hex_bb.Def_Tile_Model_Dynamics
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

namespace Tile

namespace ATAM

/-- Every occupied payload belongs to a specified finite inventory. -/
def UsesOnly {ι α : Type*} [DecidableEq α] (inventory : Finset α)
    (c : Configuration ι α) : Prop :=
  ∀ p tile, c p = some tile → tile ∈ inventory

/-- A standard aTAM system over glue identities `Label`. -/
structure System (d : ℕ) (Label : Type*) [DecidableEq Label] where
  glue : GluePhysics Label
  tileSet : Finset (TileType d (GluePort Label))
  seed : RawAssembly d (GluePort Label)
  temperature : ℕ
  temperature_pos : 0 < temperature
  seed_finite : seed.support.Finite
  seed_isAssembly : IsAssembly seed
  seed_usesOnly : UsesOnly tileSet seed
  seed_stable : Stable temperature glue.interactionLaw seed

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A legal assembly state uses the inventory and satisfies the source's
assembly and stability predicates. -/
def IsLegalAssembly (S : System d Label)
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  UsesOnly S.tileSet assembly ∧
    IsAssembly assembly ∧
      Stable S.temperature S.glue.interactionLaw assembly

/-- The state space on which the paper's production relation lives. -/
abbrev State (S : System d Label) :=
  {assembly : RawAssembly d (GluePort Label) // S.IsLegalAssembly assembly}

/-- The seed packaged as a legal system state. -/
def seedState (S : System d Label) : S.State :=
  ⟨S.seed, S.seed_usesOnly, S.seed_isAssembly, S.seed_stable⟩

/-- The larger raw assembly is obtained by adding one fresh inventory tile. -/
def AddsOne (S : System d Label)
    (before after : RawAssembly d (GluePort Label)) : Prop :=
  ∃ p tile, tile ∈ S.tileSet ∧
    Configuration.Vacant before p ∧
      after = before.place p tile

/-- Source-facing one-tile production between legal stable assemblies. -/
def OneStep (S : System d Label) (before after : S.State) : Prop :=
  S.AddsOne before.1 after.1

/-- The generic dynamics instance induced by standard one-tile aTAM growth. -/
def dynamics (S : System d Label) : Model.Dynamics S.State where
  step := S.OneStep

/-- Zero or more standard aTAM one-tile steps in a finite history.  The full
paper-facing production relation, which also admits omega results, is defined
in `Tile.ATAM.Sequence` once the pointwise limit has been constructed. -/
def FiniteProduces (S : System d Label) : S.State → S.State → Prop :=
  S.dynamics.FiniteProduces

/-- The literature's numeric name for the noncooperative model class. -/
def TemperatureOne (S : System d Label) : Prop := S.temperature = 1

/-- A source one-step really preserves the predecessor and changes only its
one advertised fresh location. -/
theorem OneStep.isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.OneStep before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  rcases h with ⟨p, tile, _, hfree, hafter⟩
  rw [hafter]
  exact Configuration.isSubconfiguration_place hfree

/-- Adding an inventory tile preserves the inventory condition. -/
theorem usesOnly_place {inventory : Finset (TileType d (GluePort Label))}
    {assembly : RawAssembly d (GluePort Label)}
    (huses : UsesOnly inventory assembly) {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)} (htile : tile ∈ inventory) :
    UsesOnly inventory (assembly.place p tile) := by
  intro q candidate hcandidate
  by_cases hqp : q = p
  · subst q
    have heq : tile = candidate := by
      exact Option.some.inj ((Configuration.place_same assembly p tile).symm.trans hcandidate)
    simpa [heq] using htile
  · apply huses q candidate
    simpa [Configuration.place, hqp] using hcandidate

/-- Inventory membership plus the finite local threshold test. -/
def CanAttach (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label)) : Prop :=
  tile ∈ S.tileSet ∧
    EnabledAt S.temperature S.glue.interactionLaw before.1 p tile

/-- Package a locally enabled fresh placement as a legal global system state.
The proof uses the stable one-cell extension theorem, not a redefinition of
global stability. -/
def attachState (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (h : S.CanAttach before p tile) : S.State := by
  rcases h with ⟨htile, hfree, hstrength⟩
  refine ⟨before.1.place p tile, ?_⟩
  refine ⟨usesOnly_place before.2.1 htile, ?_, ?_⟩
  · apply before.2.2.1.place_of_attachmentStrength p tile
    exact S.temperature_pos.trans_le hstrength
  · exact (stable_place_iff_attachmentStrength
      before.2.2.2 before.2.2.1.nonempty hfree).mpr hstrength

@[simp]
theorem attachState_val (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (h : S.CanAttach before p tile) :
    (S.attachState before p tile h).1 = before.1.place p tile := by
  rcases h with ⟨htile, hfree, hstrength⟩
  rfl

/-- Every locally enabled inventory placement is a source-facing one-step. -/
theorem canAttach_oneStep (S : System d Label) (before : S.State)
    (p : Geometry.Position d) (tile : TileType d (GluePort Label))
    (h : S.CanAttach before p tile) :
    S.OneStep before (S.attachState before p tile h) := by
  exact ⟨p, tile, h.1, h.2.1, S.attachState_val before p tile h⟩

end System

end ATAM

end Tile


