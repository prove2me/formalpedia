-- Prove2me | Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp
-- name    : Tile_Construction_Prefix_ReceiverCentre_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:32:34.345119+00:00
-- url     : https://prove2.me/theorems/6210bc82-8f1d-5faa-a256-8ad5320199e8
-- title:
--   Prefix.ReceiverCentre and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.ReaderCensus`, `Tile.Construction.Prefix.EvenFTrvDelay`, `Tile.Construction.Prefix.EvenFLft`, `Tile.Construction.Prefix.ReceiverCentre`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderCensus.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenFTrvDelay.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenFLft.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReceiverCentre.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_41.hex_8f.Def_Tile_Construction_Prefix_EvenFStem

-- source: Tile.Construction.Prefix.ReaderCensus
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

/-- The target label of frame `j`: the framed odd Q6SER HEAD launch. -/
def tgt (j : Fin 4) : String := Tile.Construction.Frames.Frozen.label j
    Tile.Construction.Labels.DRPString.portLabel

/-- The reader of frame `j`: the frame image of the literal Q6D odd HEAD LU. -/
def readerT (j : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile j Tile.Construction.Seed.FirstAttach.firstReaderTile

/-- **The census of one family**: every stock tile with the target on `−z` is the reader. -/
def Owns (j : Fin 4) (F : Tile.Construction.Family.Family String) : Prop :=
  ∀ t ∈ F.stock, t zm = some (tgt j) → t = readerT j

/-- No generator carries the target on `−z`. -/
def ZmFree (j : Fin 4) (F : Tile.Construction.Family.Family String) : Prop :=
  ∀ (i : F.Index) (l : String), F.gen i zm = some l → l ≠ tgt j

/-- `ℓ` ends with a closing bracket. -/
def EndsBr (s : String) : Prop := s.toList.getLast? = some ']'

instance (s : String) : Decidable (EndsBr s) := inferInstanceAs (Decidable (_ = _))

/-- **The LEG table fact** (generated data, `Tile.Construction.Family.FamiliesSmall.legKeys`, 74
literal keys): every face of every key is spelled in the `c43-word-` namespace. -/
def LegKeysWord : Prop :=
  ∀ t ∈ Tile.Construction.Family.FamiliesSmall.legKeys, ∀ (e : Direction 3) (l : String),
    t e = some l → l.toList.take 9 = ("c43-word-" : String).toList

section Race

open Tile.Construction.Race.Race55Source

end Race

section Ret

open Tile.Construction.Return.Source

/-- A stem that also carries no `#` byte (the side rename's needle start). -/
def HStem (s : String) : Prop :=
  ∃ p rest, Tile.Construction.Family.AlphabetPresenter.NP.Sep p ∧
    (∀ i (hi : i < p.toByteArray.size), p.toByteArray[i] ≠ ("#side0" : String).toByteArray[0]) ∧
    s = p ++ rest

end Ret

/-- A label separated from every framed `portLabel` by its stem, or ending in `]`. -/
def Good (l : String) : Prop := Stem l ∨ EndsBr l

section Z10B

end Z10B

/-- **The carried generated-table facts**, one field per table. -/
structure ReaderTables : Prop where
  /-- The four generated SELECT codebooks
  (`Tile.Construction.Family.SelectSpelling.{even,odd}{Templates,Private}`) are namespaced
  (`Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced`). -/
  cbp : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced
  /-- The generated Q6E codebook `Tile.Construction.Prefix.EvenLabelData.labelAt` has a
  `ZLabel`-separating stem on every entry
  (`Tile.Construction.Family.AlphabetPresenter.Q6ECodebookZStem`). -/
  q6e : Tile.Construction.Family.AlphabetPresenter.Q6ECodebookZStem
  /-- The 74-key literal LEG table spells every face in `c43-word-` (`LegKeysWord`). -/
  leg : LegKeysWord

end Tile.Construction.Prefix.ReaderCensus



end

-- source: Tile.Construction.Prefix.EvenFTrvDelay
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace SourceRoots

end SourceRoots

namespace FTrv

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

section Shared

end Shared

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FTrv

end Tile.Construction.Prefix.Q6EvenFExclusion



end

-- source: Tile.Construction.Prefix.EvenFLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Prefix.Q6EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A literal with a separated stem in which no LFT1 renaming pattern can start. -/
abbrev LftGood (p : String) : Prop :=
  Pre p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

/-- A constructor head: `h ++ "L"` has a separated stem and no renaming pattern starts inside
`h`. -/
abbrev LHead (h : String) : Prop :=
  Pre (h ++ "L") ∧ NoStartIn h "LFT1.END.LFT1D" ∧ NoStartIn h "LFT1D"

/-- `ℓ` begins with a rename-stable stemmed literal, or it is a constructor head followed by one of
the two names the pass renaming rewrites in place. -/
def LStem (ℓ : String) : Prop :=
  (∃ p rest, LftGood p ∧ ℓ = p ++ rest) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1.END.LFT1D" ++ rest)) ∨
    (∃ h rest, LHead h ∧ ℓ = h ++ ("LFT1D" ++ rest))

/-- Every present face of `t` carries a label satisfying `P`. -/
def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

/-- Every placed tile of `xs` satisfies `TileIn P`. -/
def AllIn (P : String → Prop) (xs : List Move) : Prop := ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLft

end Tile.Construction.Prefix.Q6EvenFExclusion



end

-- source: Tile.Construction.Prefix.ReceiverCentre
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReceiverCentre

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The receiver's decoder centre is the prime layout centre of its block. -/
theorem context_centre (context : ReceiverContext code) :
    context.centre hcode hseed =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length) := rfl

end Tile.Construction.Prefix.ReceiverCentre



end


