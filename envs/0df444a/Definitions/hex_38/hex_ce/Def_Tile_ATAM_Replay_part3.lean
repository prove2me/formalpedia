-- Prove2me | Definitions.hex_38.hex_ce.Def_Tile_ATAM_Replay_part3
-- name    : Tile_ATAM_Replay_part3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:29:56.275671+00:00
-- url     : https://prove2.me/theorems/38cea828-ae9f-4e45-bf21-599c2d9f22bf
-- title:
--   Tile.ATAM.Replay (part 3)
-- statement:
--   Collision-free replay.
--
--   Part 3 of the definition layer of module `Tile.ATAM.Replay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/Replay.lean

import Definitions.hex_75.hex_72.Def_Tile_ATAM_Replay_part2
import Definitions.hex_5b.hex_02.Def_Tile_Assembly_Configuration_part2
import Definitions.hex_20.hex_c8.Def_Tile_ATAM_LocalAttachment_part3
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

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Local enabledness is preserved when replaying into a larger assembly, as
long as the advertised target cell is still vacant. -/
theorem CanAttach.mono (S : System d Label) {small large : S.State}
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach small p tile)
    (hsub : Configuration.IsSubconfiguration small.1 large.1)
    (hfree : Configuration.Vacant large.1 p) :
    S.CanAttach large p tile :=
  ⟨hattach.1, hattach.2.mono hsub hfree⟩

/-- One explicitly oriented predecessor bond reaching the system threshold
enables a fresh inventory tile at any temperature. -/
theorem CanAttach.of_thresholdRouteStep (S : System d Label)
    (current : S.State)
    {parent child : Geometry.Position d × TileType d (GluePort Label)}
    (hparent : current.1 parent.1 = some parent.2)
    (hchildInventory : child.2 ∈ S.tileSet)
    (hchildFree : Configuration.Vacant current.1 child.1)
    (hroute : ThresholdRouteStep S.temperature
      S.glue.interactionLaw parent child) :
    S.CanAttach current child.1 child.2 := by
  rcases hroute with ⟨direction, hposition, hstrength⟩
  refine ⟨hchildInventory,
    enabledAt_of_singleSideSufficient hchildFree ⟨direction, ?_⟩⟩
  unfold contribution
  rw [hposition, hparent]
  exact hstrength

/-- Every finite-or-omega aTAM production preserves its initial raw
configuration. -/
theorem Produces.isSubconfiguration (S : System d Label)
    {before after : S.State} (h : S.Produces before after) :
    Configuration.IsSubconfiguration before.1 after.1 := by
  rcases h with hfinite | homega
  · exact hfinite.isSubconfiguration S
  · rcases homega with ⟨run, hresult⟩
    subst after
    have hstage := run.stage_le_limitRaw S 0
    rw [run.start] at hstage
    exact hstage

/-- Replay a finite source prefix inside a legal ambient state while staying
below one fixed legal upper assembly.  The result contains both the source prefix
and the ambient state. -/
theorem FiniteProduces.replayInside (S : System d Label)
    {sourceStart sourceFinish ambient upper : S.State}
    (hsource : S.FiniteProduces sourceStart sourceFinish)
    (hfinishUpper : Configuration.IsSubconfiguration sourceFinish.1 upper.1)
    (hstartAmbient : Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientUpper : Configuration.IsSubconfiguration ambient.1 upper.1) :
    ∃ merged : S.State,
      S.FiniteProduces ambient merged ∧
        Configuration.IsSubconfiguration sourceFinish.1 merged.1 ∧
          Configuration.IsSubconfiguration merged.1 upper.1 := by
  change Relation.ReflTransGen S.OneStep sourceStart sourceFinish at hsource
  induction hsource generalizing ambient upper with
  | refl =>
      exact ⟨ambient, Relation.ReflTransGen.refl,
        hstartAmbient, hambientUpper⟩
  | @tail middle sourceFinish hprefix hstep ih =>
      have hmiddleUpper :
          Configuration.IsSubconfiguration middle.1 upper.1 :=
        (hstep.isSubconfiguration S).trans hfinishUpper
      rcases ih hmiddleUpper hstartAmbient hambientUpper with
        ⟨merged, hambientMerged, hmiddleMerged, hmergedUpper⟩
      rcases (S.oneStep_iff_exists_canAttach middle sourceFinish).mp hstep with
        ⟨p, tile, hattach, rfl⟩
      have hfinishAtP :
          (S.attachState middle p tile hattach).1 p = some tile := by
        rw [S.attachState_val]
        exact Configuration.place_same middle.1 p tile
      have hupperAtP : upper.1 p = some tile :=
        hfinishUpper p tile hfinishAtP
      cases hmergedAtP : merged.1 p with
      | none =>
          have hattachMerged : S.CanAttach merged p tile :=
            hattach.mono S hmiddleMerged hmergedAtP
          let extended := S.attachState merged p tile hattachMerged
          have hmergedStep : S.OneStep merged extended :=
            S.canAttach_oneStep merged p tile hattachMerged
          have hfinishExtended : Configuration.IsSubconfiguration
              (S.attachState middle p tile hattach).1 extended.1 := by
            rw [S.attachState_val, S.attachState_val]
            exact hmiddleMerged.place p tile
          have hextendedUpper :
              Configuration.IsSubconfiguration extended.1 upper.1 := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hmergedUpper p tile hupperAtP
          exact ⟨extended, hambientMerged.tail hmergedStep,
            hfinishExtended, hextendedUpper⟩
      | some existing =>
          have hupperExisting : upper.1 p = some existing :=
            hmergedUpper p existing hmergedAtP
          have hexisting : existing = tile :=
            Configuration.value_unique hupperExisting hupperAtP
          subst existing
          have hfinishMerged : Configuration.IsSubconfiguration
              (S.attachState middle p tile hattach).1 merged.1 := by
            rw [S.attachState_val]
            exact Configuration.place_le_of_le_of_value
              hmiddleMerged p tile hmergedAtP
          exact ⟨merged, hambientMerged, hfinishMerged, hmergedUpper⟩

/-- Collision-free subassembly replay.  If an ambient legal state lies between
the start and finish of a finite source history, the missing source steps can
be replayed (and already-present steps skipped) to reach the exact finish. -/
theorem FiniteProduces.replayFromIntermediate (S : System d Label)
    {sourceStart sourceFinish ambient : S.State}
    (hsource : S.FiniteProduces sourceStart sourceFinish)
    (hstartAmbient : Configuration.IsSubconfiguration sourceStart.1 ambient.1)
    (hambientFinish : Configuration.IsSubconfiguration ambient.1 sourceFinish.1) :
    S.FiniteProduces ambient sourceFinish := by
  rcases hsource.replayInside S
      (Configuration.isSubconfiguration_refl sourceFinish.1)
      hstartAmbient hambientFinish with
    ⟨merged, hproduce, hfinishMerged, hmergedFinish⟩
  have hmergedEq : merged = sourceFinish := by
    apply Subtype.ext
    exact hmergedFinish.antisymm hfinishMerged
  simpa [hmergedEq] using hproduce

end System

end ATAM

end Tile


