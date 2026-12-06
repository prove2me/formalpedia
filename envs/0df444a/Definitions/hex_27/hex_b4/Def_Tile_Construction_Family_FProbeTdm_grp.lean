-- Prove2me | Definitions.hex_27.hex_b4.Def_Tile_Construction_Family_FProbeTdm_grp
-- name    : Tile_Construction_Family_FProbeTdm_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:26:06.956312+00:00
-- url     : https://prove2.me/theorems/27b410f2-d0fc-53bc-b8d9-ceff34f97c7a
-- title:
--   Family.FProbeTdm and 11 more modules
-- statement:
--   Definition layer of 12 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Family.FSideStems`, `Tile.Construction.Family.FChainTdn`, `Tile.Construction.Family.FChainTrv`, `Tile.Construction.Family.FProbeStems`, `Tile.Construction.Family.ProbeTailOwnLftSource`, `Tile.Construction.Family.FSideTdm`, `Tile.Construction.Family.FSideTrv`, `Tile.Construction.Family.FSideTdn`, `Tile.Construction.Family.FSideLft`, `Tile.Construction.Family.FProbeTrv`, `Tile.Construction.Family.FProbeTdn`, `Tile.Construction.Family.FProbeTdm`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FSideStems.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FChainTdn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FChainTrv.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FProbeStems.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/ProbeTailOwnLftSource.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FSideTdm.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FSideTrv.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FSideTdn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FSideLft.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FProbeTrv.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FProbeTdn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FProbeTdm.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_4f.hex_7f.Def_Tile_Construction_Family_ProbeTailFCombinedTransport
import Definitions.hex_6a.hex_a2.Def_Tile_Construction_Family_FChainStems

-- source: Tile.Construction.Family.FSideStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

open Tile.Construction.Family.OwnedCore

/-- The combined heads. -/
abbrev H : List String := Tile.Construction.Family.ProbeTailFCombinedTransport.heads

/-- `ℓ` has a literal prefix separated from every combined head. -/
def Pre (ℓ : String) : Prop := ∃ p, Sep p H ∧ p.toList <+: ℓ.toList

/-- `ℓ` begins with a literal stem separated from every combined head. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p H ∧ ℓ = p ++ rest

/-- `ℓ` is not side-tagged. -/
def NotSide (ℓ : String) : Prop := ∀ (a : String) (k : Fin 4), ℓ ≠ a ++ ("#side" ++ toString k.val)

/-- The side-tag aware F source predicate for the combined heads. -/
abbrev OK (ℓ : String) : Prop :=
  Tile.Construction.Family.ProbeTailFSourceTransport.SepStem H ℓ ∨
      (Tile.Construction.Family.ProbeTailOwnStrings.Unframed ℓ ∧ NotSide ℓ)

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FChainTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

end TdnStem

end FTdn

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FChainTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.AlphabetPresenter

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

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FProbeStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

/-- The combined heads. -/
abbrev H : List String := Tile.Construction.Family.ProbeTailFCombinedTransport.heads

/-- `ℓ` has a literal prefix separated from every combined head. -/
def Pre (ℓ : String) : Prop := ∃ p, Sep p H ∧ p.toList <+: ℓ.toList

/-- `ℓ` begins with a literal stem separated from every combined head. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p H ∧ ℓ = p ++ rest

/-- The F source-exclusion predicate for the combined heads. -/
abbrev OK (ℓ : String) : Prop := Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK H ℓ

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.ProbeTailOwnLftSource
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.ProbeTailOwnLftSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

abbrev H : List String := Tile.Construction.Family.ProbeTailFCombinedTransport.heads

abbrev PStem (s : String) : Prop :=
  Tile.Construction.Family.ProbeTailFSourceTransport.SepStem H s

abbrev Mixed (s : String) : Prop :=
  Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK H s

/-- The heads `H` as character lists, written out once.  A closed stem is then checked against
these lists, so the kernel decodes only the stem's own literal, not every head string again
for every stem. -/
def HL : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
      '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
      'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'n', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'i', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'c', 'p', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'o', ',', 'o', ':',
       'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'q', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'd', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 's', 'a', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'o', ',', 'o', ':', 'k',
       'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'n', 'p', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'o', ',',
       'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'o',
       ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '[',
       'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'o', ',', 'o', ':',
       'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'P',
       'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o',
       ',', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o',
       ',', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'o', ',', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'o', ',', 't', 'e', 'r', 'm', 'i', 'n', 'a', 'l', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'n', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'i', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'c', 'p', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'e', ',', 'e', ':',
       'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k',
       'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',',
       'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e',
       ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '[',
       'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':',
       'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ',', 'P',
       'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e',
       ',', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e',
       ',', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'e', ',', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'e', ',', 't', 'e', 'r', 'm', 'i', 'n', 'a', 'l', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'e', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l', 'o', 'w', 'e', 'r', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w', 'e', 's', 't', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h', 'e', 'a', 'd', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'b', 'r', 'i', 'd', 'g', 'e', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i', 'l', '-', 'f',
       'o', 'r', 'k', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w', 'e', 'r', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's', 't', '-', 'i',
       'n', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r', 'i', 'v', 'e',
       '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p', 'e', 'r', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', '2', '-', 'p', 'o', 'r', 't', '[', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'w', 'o', 'r', 'k', 'i', 'n',
       'g', '-', 'r', 'e', 's', 'e', 't', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'p', 'e', 'r', 'i', 'o', 'd',
       'i', 'c', '-', 'r', 'e', 't', 'u', 'r', 'n', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'i', 'r', 'e', 'c', 't',
       '-', 'r', 'e', 't', 'u', 'r', 'n', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'o', 'd', 'd', '[']]

def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

def AllIn (P : String → Prop) (xs : List Move) : Prop :=
  ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end Tile.Construction.Family.ProbeTailOwnLftSource



end

-- source: Tile.Construction.Family.FSideTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSide

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → OK l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FTdm

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FSideTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSide

namespace FTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every present face label of `t` is `OK`. -/
def TileOK (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → OK l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

/-- Every placed tile of `L` has only `OK` face labels. -/
def AllOK (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileOK x.2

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

end FTrv

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FSideTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSide

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

/-- Every present face of the tile carries an `OK` label. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → OK l

/-- An optional face value is absent or `OK`. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → OK l

end FTdn

end Tile.Construction.Family.FSide



end

-- source: Tile.Construction.Family.FSideLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FSideLft

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

abbrev H : List String := Tile.Construction.Family.ProbeTailFCombinedTransport.heads

abbrev PStem (s : String) : Prop :=
  Tile.Construction.Family.ProbeTailFSourceTransport.SepStem H s

abbrev Mixed (s : String) : Prop :=
  Tile.Construction.Family.FSide.OK s

def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

def AllIn (P : String → Prop) (xs : List Move) : Prop :=
  ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end Tile.Construction.Family.FSideLft



end

-- source: Tile.Construction.Family.FProbeTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every present face label of `t` is `OK`. -/
def TileOK (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → OK l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

/-- Every placed tile of `L` has only `OK` face labels. -/
def AllOK (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileOK x.2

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

end FTrv

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

/-- Every present face of the tile carries an `OK` label. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → OK l

/-- An optional face value is absent or `OK`. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → OK l

end FTdn

end Tile.Construction.Family.FProbe



end

-- source: Tile.Construction.Family.FProbeTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FProbe

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → OK l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FTdm

end Tile.Construction.Family.FProbe



end


