-- Prove2me | Definitions.hex_0b.hex_5d.Def_Tile_Construction_Return_KeyedReturnContact_grp
-- name    : Tile_Construction_Return_KeyedReturnContact_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:14:50.862922+00:00
-- url     : https://prove2.me/theorems/0b5dec67-71a3-43e4-8791-c6da4bfb3ea9
-- title:
--   Return.KeyedReturnContact and 8 more modules
-- statement:
--   Definition layer of 9 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Return.RetStripGrammar`, `Tile.Construction.Return.RetReplacePrefix`, `Tile.Construction.Return.DescriptorFacts`, `Tile.Construction.Return.PeriodicReturnSupport`, `Tile.Construction.Return.LabelShape`, `Tile.Construction.Return.PeriodicReturnSpelling`, `Tile.Construction.Return.KeyedFibre`, `Tile.Construction.Return.RetLabels`, `Tile.Construction.Return.KeyedReturnContact`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetStripGrammar.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetReplacePrefix.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/DescriptorFacts.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/PeriodicReturnSupport.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/LabelShape.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/PeriodicReturnSpelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedFibre.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RetLabels.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/KeyedReturnContact.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_de.hex_11.Def_Tile_Construction_Return_RetNativeJ
import Definitions.hex_c7.hex_f8.Def_Tile_Construction_Passes_Delay_StationParents_grp

-- source: Tile.Construction.Return.RetStripGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetStripGrammar

open Tile.Construction.Return.Source

def centreStem : String := "c43-r1-R5-centre-port["

def Safe9 (s : String) : Prop :=
  9 ≤ s.toList.length ∧ s.toList.take 9 ≠ centreStem.toList.take 9

end Tile.Construction.Return.RetStripGrammar



end

-- source: Tile.Construction.Return.RetReplacePrefix
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetReplacePrefix

/-- No occurrence of `pat` can start at a byte of `p`: a byte mismatch
witness lies wholly inside `p`. -/
def NoStartIn (p pat : String) : Prop :=
  ∀ q, q < p.toByteArray.size → ∃ k, k < pat.toByteArray.size ∧
    q + k < p.toByteArray.size ∧ p.toByteArray[q + k]? ≠ pat.toByteArray[k]?

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end Tile.Construction.Return.RetReplacePrefix



end

-- source: Tile.Construction.Return.DescriptorFacts
section

set_option autoImplicit false

namespace Tile.Construction.Return.DescriptorFacts

open Tile.Construction.Return.Source

/-- The unchanged two-way BF-prefix exclusion used by the original census. -/
def Sep (s : String) : Prop :=
  ¬ s.toList <+: ("c43-r1-BF" : String).toList ∧
    ¬ ("c43-r1-BF" : String).toList <+: s.toList

instance (s : String) : Decidable (Sep s) := by
  unfold Sep
  infer_instance

end Tile.Construction.Return.DescriptorFacts



end

-- source: Tile.Construction.Return.PeriodicReturnSupport
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

def TwoSupported {Label : Type} (t : PhysicalTile 3 Label) : Prop :=
  ∃ a b : Direction 3, ∀ e, e ≠ a → e ≠ b → t e = none

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.LabelShape
section

set_option autoImplicit false

namespace Tile.Construction.Return.LabelShape

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

/-- A text piece of a return label: no start of the tag, no `#` byte, no `'#'` character. -/
def RetPiece (t : String) : Prop :=
  NoStartIn t "c43-r1-RET:" ∧ NoByte 35 t ∧ '#' ∉ t.toList

/-- The three stems that follow the tag. -/
def RetStem (p : String) : Prop :=
  p = "ret[" ∨ p = "seed-link" ∨ p = "R5-centre-port["

section Injective

open Tile.Construction.Return.BodyGrammar

open Tile.Construction.Labels.SourceSpell (ChainFamily)

/-- Offset and numeral limit of each chain family's index range in `bodyAt`. -/
def famSpan : ChainFamily → Nat × Nat
  | .acont => (2, 39)
  | .ain => (41, 8)
  | .astop => (49, 12)
  | .bcont => (61, 32)
  | .bin => (93, 18)
  | .bstop => (111, 28)
  | .c => (139, 12)
  | .dcont => (151, 34)
  | .start => (185, 91)
  | .dstop => (0, 0)

/-- Position of a port in `portAt`. -/
def portIndex : Port → Nat
  | .aEntry => 0
  | .ainCont => 1
  | .ainFork => 2
  | .ainStop => 3
  | .bEntry => 4
  | .binCont => 5
  | .binFork => 6
  | .binStop => 7
  | .dCont => 8
  | .dEntry => 9
  | .dGate => 10
  | .dStop => 11
  | .konn => 12

/-- The index of a wire body: a left inverse of `bodyAt` on `[2, 289)`. -/
def bodyIndex : Body → Nat
  | .chain f ds => (famSpan f).1 + List.idxOf ds (numeralsBelow (famSpan f).2)
  | .port p => 276 + portIndex p

end Injective

end Tile.Construction.Return.LabelShape



end

-- source: Tile.Construction.Return.PeriodicReturnSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Return

def mark : Port → Char
  | .entrance _ => 'e'
  | .middle _ => 'm'
  | .terminal _ => 't'
  | .forkIn => 'f'
  | .continuePort => 'c'
  | .stopPort => 's'
  | .fromHead => 'o'
  | .toQ0 => '-'

end Tile.Construction.Return.PeriodicReturnFibres



end

-- source: Tile.Construction.Return.KeyedFibre
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedFibre

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role spell launchSpell stem keyName parityName phaseName)

/-- The first characters of every non-launch stem. -/
def stemHeads : List (List Char) :=
  ["edge[".toList, "reset-tail-fork[".toList, "reset-lower[".toList, "reset-west-in[".toList,
    "reset-arrive[".toList, "reset-upper[".toList]

/-- `c43-r1-BF<k>` as characters. -/
def bfk (k : Fin 4) : List Char :=
  ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F', Char.ofNat (48 + k.val)]

section Station

open Tile.Construction.Family.SelectSpelling (nativeSpell? evenTemplates oddTemplates keyNames stationNames evenPrivate oddPrivate)

open Tile.Construction.Select.Select

/-- A literal face check on the extras: key heads carry the reset class `R` with one key value on
`-y` and a class `< 4` with no value on `+z`; every other face is blank. -/
def extraFace (R : ℕ) (q : Direction 3) : Option Label → Bool
  | none => true
  | some (c, vals) =>
    (decide (q = Tile.Construction.Family.SelectKeyedRoute.ym) && decide (c = R) &&
      (match vals with | [w] => decide (w < 4) | _ => false)) ||
    (decide (q = Tile.Construction.Family.SelectKeyedRoute.zp) && decide (c < 4) && vals.isEmpty)

end Station

section Fibre

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

/-- The frame rotation of the side-`side` CBP family. -/
abbrev σ (side : Fin 4) : Equiv.Perm (Direction 3) :=
  Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side).val)

/-- The installed keyed-return tile of role `r`. -/
def keyedTile (side : Fin 4) (parity : Bool) (key : Key) (r : Role) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (Tile.Construction.Family.SelectKeyedRoute.sourceTile side ⟨parity, key, r⟩)

/-- The framed keyed label. -/
abbrev keyedLabel (side : Fin 4) (parity : Bool) (key : Key) (π : Port) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (spell side parity key π)

/-- The fibre conclusion: a keyed tile carrying the port on the unrotated face, or the
station key-head `+z` face (port `tailEdge 0`). -/
def Concl (side : Fin 4) (parity : Bool) (key : Key) (π : Port) (t : PhysicalTile 3 String)
    (q : Direction 3) : Prop :=
  (∃ r : Role, Tile.Construction.Family.SelectKeyedRoute.sourceFaces r q = some π ∧
      t = keyedTile side parity key r) ∨
    (π = .tailEdge 0 ∧ q = Tile.Construction.Family.SelectKeyedRoute.zp)

end Fibre

end Tile.Construction.Return.KeyedFibre



end

-- source: Tile.Construction.Return.RetLabels
section

set_option autoImplicit false

namespace Tile.Construction.Return.RetLabels

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.Generated (Label)

open Tile.Construction.Return.RoleData (labelName)

open Tile.Construction.Return.SourceDecomposition (stripDriver sourceName repairName)

open Tile.Construction.Return.RetNativeJ (sideName)

/-- `stripDriver (labelName k)` in closed, `.replace`-free form
(`Tile.Construction.Seed.RootedNative.stripDriver_structural`). -/
def stripped (k : Label) : String :=
  if k.val = 0 then "c43-r1-win-climb[in]"
  else "c43-r1-" ++ String.ofList ((labelName k).toList.drop 11)

/-- The RET namespace head: a label beginning with `c43-r1-ret[`. -/
def RetNs (ℓ : String) : Prop := ("c43-r1-ret[" : String).toList <+: ℓ.toList

instance (ℓ : String) : Decidable (RetNs ℓ) := by unfold RetNs; infer_instance

/-- The side tag `#side<s>`. -/
def tag (s : Fin 4) : String := "#side" ++ toString s.val

section TextCertificates

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

end TextCertificates

/-- The native RET label spelling of side `s`, frame `2`: the label map of
`Tile.Construction.Return.RetNativeJ.fN 2 s` (`fN_face`). -/
def spellL (s : Fin 4) (k : Label) : String :=
  Tile.Construction.Frames.Frozen.label 2 (sideName s (repairName k))

end Tile.Construction.Return.RetLabels



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

/-- The placed spelled move of a reference body move. -/
def placeMove (side : Fin 4) (odd : Bool) (key : Key) (f : NativeFrame)
    (a : PhysicalMove 3 Port) : Position 3 × PhysicalTile 3 String :=
  (f.place a.1, Tile.Construction.Frames.Frozen.tile
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
      (GlueLift.liftTile (spell side odd key) a.2))

end Tile.Construction.Return.KeyedReturnContact



end


