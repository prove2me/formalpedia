-- Prove2me | Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
-- name    : Tile_Construction_Family_FChainLft_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:08:25.825138+00:00
-- url     : https://prove2.me/theorems/15c27593-910d-4bf2-8077-323cccba34df
-- title:
--   Family.FChainLft and 12 more modules
-- statement:
--   Definition layer of 13 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Family.FCentreFree`, `Tile.Construction.Family.CentreFree`, `Tile.Construction.Family.CensusA`, `Tile.Construction.Family.GateFibre3`, `Tile.Construction.Family.OwnedFamFLft`, `Tile.Construction.Family.OwnedFamFTrv`, `Tile.Construction.Family.OwnedFamFTdn`, `Tile.Construction.Family.OwnedFamFTdm`, `Tile.Construction.Family.OwnedSourceClosed`, `Tile.Construction.Family.CensusF`, `Tile.Construction.Family.CensusB`, `Tile.Construction.Family.FChainTdm`, `Tile.Construction.Family.FChainLft`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FCentreFree.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/CentreFree.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/CensusA.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/GateFibre3.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFLft.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFTrv.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFTdn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamFTdm.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedSourceClosed.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/CensusF.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/CensusB.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FChainTdm.lean and 1 more modules

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_37.hex_d7.Def_Tile_Construction_Family_OwnedFamFStems
import Definitions.hex_f3.hex_d9.Def_Tile_Construction_Family_OwnedBaseAtWalk
import Definitions.hex_33.hex_58.Def_Tile_Construction_Prefix_PrefixeTypedOff
import Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
import Definitions.hex_6a.hex_a2.Def_Tile_Construction_Family_FChainStems
import Definitions.hex_7e.hex_68.Def_Tile_Construction_Family_TipFibreCensus
import Definitions.hex_de.hex_d3.Def_Tile_Construction_Return_RetResidue
import Definitions.hex_eb.hex_07.Def_Tile_Construction_Return_CdNativeJ

-- source: Tile.Construction.Family.FCentreFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FCentreStructuralProof

/-- A head incompatible with the centre-port stem in either prefix direction. -/
def CentreSep (p : String) : Prop :=
  ¬ p.toList <+: centreStem.toList ∧ ¬ centreStem.toList <+: p.toList

instance (p : String) : Decidable (CentreSep p) := by
  unfold CentreSep
  infer_instance

/-- A literal centre-separating head followed by an arbitrary suffix. -/
def CentreStem (ℓ : String) : Prop :=
  ∃ p rest, CentreSep p ∧ ℓ = p ++ rest

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → CentreStem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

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

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  CentreSep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- `ℓ` begins with a rename-stable separating literal stem. -/
def LStem (ℓ : String) : Prop := ∃ p rest, LftGood p ∧ ℓ = p ++ rest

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

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → CentreStem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L,
    TileStem m.2

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → CentreStem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → CentreStem l

end TdnStem

end FLCTdn

open Tile.Construction.Family.F0TaggedCore

end FCentreStructuralProof

end Tile.Construction.Family.FamNativeCentre

namespace Tile.Construction.Family.FamNativeCentre

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.CentreFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeCentre

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

namespace Z10BCentreProof

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- A witnessed character, before the end of the fixed centre stem, differs. -/
def Head (ℓ : String) : Prop :=
  ∃ k c, k < centreStem.toList.length ∧ ℓ.toList[k]? = some c ∧
    some c ≠ centreStem.toList[k]?

/-- Face labels of a family all have a character separating them from the centre stem. -/
abbrev FaceHead (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Head ℓ)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end Z10BCentreProof

end Tile.Construction.Family.FamNativeCentre



end

-- source: Tile.Construction.Family.CensusA
section

set_option autoImplicit false

namespace Tile.Construction.Family.CensusA

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Return.RetLabels (RetNs)

/-- The namespace head as a character list. -/
abbrev gStem : List Char := ("c43-r1-ret[" : String).toList

/-- A literal stem `p` separates from the RET namespace. -/
def Sep (p : String) : Prop :=
  p.toList ≠ [] ∧ ¬ p.toList <+: gStem ∧ ¬ gStem <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep; infer_instance

/-- `ℓ` begins with a separating literal stem. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

/-- A family carries no RET-namespace label on any face. -/
def RetFree (f : Fam) : Prop :=
  (r5Inventory.family f).FaceLabelsIn (fun _ l => ¬ RetNs l)

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Family.CensusA



end

-- source: Tile.Construction.Family.GateFibre3
section

open Tile.Construction.Return.CdNativeJ (gateTile)

set_option autoImplicit false

namespace Tile.Construction.Family.GateFibre3

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Native.QT (rhoPow)

/-- The fixed head of every climb label. -/
def G : String := "c43-r1-win-climb[in]#side"

/-- The climb label of side `s` in frame `frame`. -/
def climbLabel (s frame : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label frame (Tile.Construction.Race.Race55Source.spell
      (s, .climb))

/-- A family carries the climb label on no face. -/
def ClimbFree (s frame : Fin 4) (f : Fam) : Prop :=
  (r5Inventory.family f).FaceLabelsIn (fun _ l => l ≠ climbLabel s frame)

/-- The target head as a character list. -/
def gStem : List Char := G.toList

/-- A literal stem `p` separates from the gate target. -/
def Sep (p : String) : Prop :=
  p.toList ≠ [] ∧ ¬ p.toList <+: gStem ∧ ¬ gStem <+: p.toList

instance (p : String) : Decidable (Sep p) := by unfold Sep gStem G; infer_instance

/-- `ℓ` begins with a separating literal stem. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p ∧ ℓ = p ++ rest

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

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

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  Sep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- `ℓ` begins with a rename-stable separating literal stem. -/
def LStem (ℓ : String) : Prop := ∃ p rest, LftGood p ∧ ℓ = p ++ rest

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

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The target head, spelled out. -/
abbrev gList : List Char :=
  ['c','4','3','-','r','1','-','w','i','n','-','c','l','i','m','b','[','i','n',']','#','s','i','d',
      'e']

/-- One separating character from the gate target. -/
def Head (ℓ : String) : Prop :=
  ∃ k, k < 25 ∧ ∃ c, ℓ.toList[k]? = some c ∧ some c ≠ gList[k]?

abbrev FaceHead (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Head ℓ)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end FLCZ10B

section Seed

open Tile.Construction.Family.Seed

end Seed

section Drp

open Tile.Construction.Labels.DRPString

open Tile.Construction.Seed.RootedNative (Pre)

/-- Every face of `t` carries a stemmed label. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ d v, t d = some v → Stem v

end Drp

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre)

/-- Codebook `Tile.Construction.Family.SelectSpelling.evenTemplates`: every class template is
`c43-r1-BF0:`-rooted. -/
def CbpEvenTemplates : Prop :=
  ∀ (i : Nat) (t : Nat × Bool × String), evenTemplates[i]? = some t → Pre "c43-r1-BF0:" t.2.2

/-- Codebook `Tile.Construction.Family.SelectSpelling.oddTemplates`. -/
def CbpOddTemplates : Prop :=
  ∀ (i : Nat) (t : Nat × Bool × String), oddTemplates[i]? = some t → Pre "c43-r1-BF0:" t.2.2

/-- Codebook `Tile.Construction.Family.SelectSpelling.evenPrivate`: every route-private entry is
CBP-native. -/
def CbpEvenPrivate : Prop := ∀ (i : Nat) (x : String), evenPrivate[i]? = some x → CBPNative x

/-- Codebook `Tile.Construction.Family.SelectSpelling.oddPrivate`. -/
def CbpOddPrivate : Prop := ∀ (i : Nat) (x : String), oddPrivate[i]? = some x → CBPNative x

end CBP

section Q6E

/-- Codebook `Tile.Construction.Prefix.EvenLabelData.labelAt`: every entry has a gate-separated stem
or is the lookup default `""`. -/
def Q6ECodebookGate : Prop :=
  ∀ k : Nat, Stem (Tile.Construction.Prefix.EvenLabelData.labelAt k) ∨
      Tile.Construction.Prefix.EvenLabelData.labelAt k = ""

end Q6E

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section Race55

open Tile.Construction.Race.Race55Source

end Race55

section RetC

open Tile.Construction.Return.SourceDecomposition

open Tile.Construction.Return.Generated (Label)

end RetC

section Fibre

open Tile.Construction.Return.Generated (Label)

open Tile.Construction.Family.GateFibre2 (CbpEvenTemplates CbpOddTemplates CbpEvenPrivate CbpOddPrivate)

end Fibre

section Asm2

open Tile.ATAM.R5Service (Macro)

open Tile.Construction.Return.Generated (Label inventoryTileAt cprimeIn)

open Tile.Construction.Return.RetNativeJ (rotD)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Labels.CDprime (Port sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

open Classical in
/-- **The selected slot's C′/D′ spelling with the installed seams**: `c 0` is the installed RET
spelling `fS 2 s` of the C′ input row, the gate stand-in is the installed side gate
`BGATE_SIDE<s>_F2`, every other tile goes through `g`. -/
noncomputable def fCS (s : Fin 4) (g : PhysicalTile 3 Port → PhysicalTile 3 String)
    (t : PhysicalTile 3 Port) : PhysicalTile 3 String :=
  if t = sourceFaces (.c 0) then fS 2 s (inventoryTileAt cprimeIn.row)
  else if t = gateTile then Tile.Construction.Frames.FrozenBgateSides.key s 2
  else g t

end Asm2

end Tile.Construction.Family.GateFibre3



end

-- source: Tile.Construction.Family.OwnedFamFLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF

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

/-- An odd head: `h ++ "L"` has a separated stem and no renaming pattern starts inside `h`. -/
abbrev LHead (h : String) : Prop :=
  Pre (h ++ "L") ∧ NoStartIn h "LFT1.END.LFT1D" ∧ NoStartIn h "LFT1D"

/-- `ℓ` begins with a rename-stable stemmed literal, or it is an odd head followed by one of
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

end Tile.Construction.Family.OwnedFamF



end

-- source: Tile.Construction.Family.OwnedFamFTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF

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

end Tile.Construction.Family.OwnedFamF



end

-- source: Tile.Construction.Family.OwnedFamFTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF.FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

end TdnStem

end Tile.Construction.Family.OwnedFamF.FTdn



end

-- source: Tile.Construction.Family.OwnedFamFTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.OwnedFamF.FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end Tile.Construction.Family.OwnedFamF.FTdm



end

-- source: Tile.Construction.Family.OwnedSourceClosed
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSourceClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Family.OwnedSource.xsT

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned (Sz)

open Tile.Construction.Family.OwnedFrameZero (oddHeads)

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Family.OwnedBaseRecv

open Tile.Construction.Family.OwnedBaseAtWalk

open Tile.Construction.Prefix.PrefixeTypedOff (Off)

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Transition (step)

open Tile.Construction.Prefix.PrefixStructuralReader (Label readerTile readerPos readerPiece)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece forkTile nativePiece resetKey)

open Tile.Construction.Passes.Choice (mapMoveR)

noncomputable section

/-- The spelled fork of a visited station. -/
abbrev fkS (t : State × Bool × List Bool) : PhysicalTile 3 String :=
  physicalSpell (forkTile true t.1 t.2.1)

/-- Seed, DROP7, return, PROBE: a stem, off the namespace, or the launch literal. -/
def Cls3 (ℓ : String) : Prop := StemIn P ℓ ∨ Off ℓ ∨ ℓ =
    Tile.Construction.Labels.DRPString.portLabel

/-- Working reset: a stem or the reset entry. -/
def ClsW (ℓ : String) : Prop := StemIn P ℓ ∨ ℓ = Tile.Construction.Prefix.WorkingReset.resetEntry

/-- Seal: a stem or off the namespace. -/
def ClsS (ℓ : String) : Prop := StemIn P ℓ ∨ Off ℓ

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end

end Tile.Construction.Family.OwnedSourceClosed



end

-- source: Tile.Construction.Family.CensusF
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.CensusF

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Return.RetLabels (RetNs)

open Tile.Construction.Family.CensusA

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- Every present face label of `t` begins with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has only stemmed face labels. -/
def AllStem (L : List (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∀ x ∈ L, TileStem x.2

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

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

/-- A separating literal stem in which no LFT1 renaming pattern can start. -/
def LftGood (p : String) : Prop :=
  Sep p ∧ NoStartIn p "LFT1.END.LFT1D" ∧ NoStartIn p "LFT1D"

instance (p : String) : Decidable (LftGood p) := by unfold LftGood; infer_instance

/-- `ℓ` begins with a rename-stable separating literal stem. -/
def LStem (ℓ : String) : Prop := ∃ p rest, LftGood p ∧ ℓ = p ++ rest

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

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

/-- Every present face of the tile carries a label with a separating stem. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ e l, t e = some l → Stem l

/-- An optional face value is absent or a stemmed label. -/
def OS (v : Option String) : Prop := ∀ l, v = some l → Stem l

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Family.CensusF



end

-- source: Tile.Construction.Family.CensusB
section

set_option autoImplicit false

namespace Tile.Construction.Family.CensusB

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

open Tile.Construction.Return.RetLabels (RetNs)

open Tile.Construction.Family.CensusA

namespace FLCZ10B

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

/-- The target head, spelled out. -/
abbrev gList : List Char :=
  ['c','4','3','-','r','1','-','r','e','t','[']

/-- One separating character from the namespace head. -/
def Head (ℓ : String) : Prop :=
  ∃ k, k < 11 ∧ ∃ c, ℓ.toList[k]? = some c ∧ some c ≠ gList[k]?

abbrev FaceHead (F : Family String) : Prop := F.FaceLabelsIn (fun _ ℓ => Head ℓ)

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

end FLCZ10B

section Seed

open Tile.Construction.Family.Seed

end Seed

section Drp

open Tile.Construction.Labels.DRPString

open Tile.Construction.Seed.RootedNative (Pre)

/-- Every face of `t` carries a stemmed label. -/
def TS (t : PhysicalTile 3 String) : Prop := ∀ d v, t d = some v → Stem v

end Drp

section CBP

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Seed.RootedNative (CBPNative cbpLft CBPCodebookNamespaced Pre)

end CBP

section Q6E

end Q6E

end Tile.Construction.Family.CensusB



end

-- source: Tile.Construction.Family.FChainTdm
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

namespace FTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

/-- Every nonblank face of `t` carries a label with a separating stem. -/
def TileStem (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → Stem l

/-- Every placed tile of `L` has stems on all its faces. -/
def MovesStem (L : List Tile.Construction.Passes.Tdm.North.Move) : Prop := ∀ m ∈ L, TileStem m.2

end TdmHard

end FTdm

end Tile.Construction.Family.FChain



end

-- source: Tile.Construction.Family.FChainLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FChain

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

/-- An odd head: `h ++ "L"` has a separated stem and no renaming pattern starts inside `h`. -/
abbrev LHead (h : String) : Prop :=
  Pre (h ++ "L") ∧ NoStartIn h "LFT1.END.LFT1D" ∧ NoStartIn h "LFT1D"

/-- `ℓ` begins with a rename-stable stemmed literal, or it is an odd head followed by one of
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

end Tile.Construction.Family.FChain



end


