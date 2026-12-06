-- Prove2me | Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
-- name    : Tile_Construction_Select_ShapeFacts_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:08:41.326344+00:00
-- url     : https://prove2.me/theorems/067718b9-d30f-5ec5-9fdc-4bbee78331ec
-- title:
--   Select.ShapeFacts and 6 more modules
-- statement:
--   Definition layer of 7 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Select.BF2oOut`, `Tile.Construction.Select.BF3oOut`, `Tile.Construction.Select.BF1oOut`, `Tile.Construction.Select.BF0eOut`, `Tile.Construction.Select.BF0oOut`, `Tile.Construction.Select.Fibres`, `Tile.Construction.Select.ShapeFacts`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Select_Select_BF_out_headerCheck`, `Tile_Construction_Select_Select_BF1e_out_headerCheck`, `Tile_Construction_Select_Select_BF3e_out_headerCheck`, `Tile_Construction_Select_Select_BF_out_scanCheck`, `Tile_Construction_Select_Select_BF_out_endCheck`, `Tile_Construction_Select_Select_BF1e_out_scanCheck` and others, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF2oOut.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF3oOut.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF1oOut.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF0eOut.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/BF0oOut.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Fibres.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/ShapeFacts.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_91.hex_d6.Def_Tile_Construction_Select_BondGraph
import Theorems.hex_ed.hex_37.Thm_Tile_Construction_Select_Select_BF_out_headerCheck
import Definitions.hex_0a.hex_d6.Def_Tile_Construction_Select_BF2eOut
import Definitions.hex_1b.hex_4b.Def_Tile_Construction_Select_BF0oInstance
import Theorems.hex_9f.hex_04.Thm_Tile_Construction_Select_Select_BF1e_out_headerCheck
import Theorems.hex_fa.hex_6b.Thm_Tile_Construction_Select_Select_BF3e_out_headerCheck
import Theorems.hex_37.hex_2b.Thm_Tile_Construction_Select_Select_BF_out_scanCheck
import Definitions.hex_82.hex_65.Def_Tile_Construction_Labels_SelExhaustion
import Definitions.hex_f1.hex_6b.Def_Tile_Construction_Select_BF1oInstance
import Theorems.hex_8d.hex_28.Thm_Tile_Construction_Select_Select_BF_out_endCheck
import Theorems.hex_de.hex_d4.Thm_Tile_Construction_Select_Select_BF1e_out_scanCheck
import Theorems.hex_9e.hex_2b.Thm_Tile_Construction_Select_Select_BF3e_out_scanCheck
import Definitions.hex_83.hex_05.Def_Tile_Construction_Select_BF3oInstance
import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
import Theorems.hex_29.hex_c9.Thm_Tile_Construction_Select_Select_BF1e_out_endCheck
import Theorems.hex_c5.hex_7e.Thm_Tile_Construction_Select_Select_BF3e_out_endCheck

-- source: Tile.Construction.Select.BF2oOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- OUT codes: ((phase), (D count, dig, insel, seg, tgt, ok)) ↦ table state. -/
def outCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ) := BF2e.outCode

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- OUT codes: ((phase), (D count, dig, insel, seg, tgt, ok)) ↦ table state. -/
def outCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ) := BF3e.outCode

/-- **The BF3o machine table is the `BF3e` machine table.** -/
theorem tables_agree_e : Data.TablesAgree [] BF3e.data data :=
  Data.TablesAgree.of_eq
    (show BF3e.optTable = BF3o.optTable by simp only [BF3e.optTable, BF3o.optTable])
    (show BF3e.keyTable = BF3o.keyTable by simp only [BF3e.keyTable, BF3o.keyTable])
    (show [BF3e.keyALIGN, BF3e.keyFUP, BF3e.keyPACE, BF3e.keyBterm] =
      [BF3o.keyALIGN, BF3o.keyFUP, BF3o.keyPACE, BF3o.keyBterm] from rfl)

/-- **The OUT symbol check** (the `BF3e` check, transferred). -/
theorem out_scanCheck :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  tables_agree_e.scanCheckB (Data.all_out_nil _) BF3e.out_scanCheck

theorem out_endCheck :
    data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true :=
  tables_agree_e.endScanCheckB (Data.all_out_nil _) BF3e.out_endCheck

theorem out_headerCheck : data.headerScanCheckB (outCodeOf outCode) outStart (ph0, oq0N) = true :=
  tables_agree_e.headerScanCheckB rfl BF3e.out_headerCheck

/-- **The BF3o table is a certified OUT table** (winner side `3`). -/
def outTable : BFOutTable where
  base := table
  side := ⟨side, by decide⟩
  outStart := outStart
  keyBterm := keyBterm
  outCode := outCode
  out_scan := out_scanCheck
  out_end := out_endCheck
  out_header := out_headerCheck
  out_start := by decide +kernel
  live := by decide +kernel

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Select.BF1oOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- OUT codes: ((phase), (D count, dig, insel, seg, tgt, ok)) ↦ table state. -/
def outCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ) := BF1e.outCode

/-- **The BF1o machine table is the `BF1e` machine table.** -/
theorem tables_agree_e : Data.TablesAgree [] BF1e.data data :=
  Data.TablesAgree.of_eq
    (show BF1e.optTable = BF1o.optTable by simp only [BF1e.optTable, BF1o.optTable])
    (show BF1e.keyTable = BF1o.keyTable by simp only [BF1e.keyTable, BF1o.keyTable])
    (show [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] =
      [BF1o.keyALIGN, BF1o.keyFUP, BF1o.keyPACE, BF1o.keyBterm] from rfl)

/-- **The OUT symbol check** (the `BF1e` check, transferred). -/
theorem out_scanCheck :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  tables_agree_e.scanCheckB (Data.all_out_nil _) BF1e.out_scanCheck

theorem out_endCheck :
    data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true :=
  tables_agree_e.endScanCheckB (Data.all_out_nil _) BF1e.out_endCheck

theorem out_headerCheck : data.headerScanCheckB (outCodeOf outCode) outStart (ph0, oq0N) = true :=
  tables_agree_e.headerScanCheckB rfl BF1e.out_headerCheck

/-- **The BF1o table is a certified OUT table** (winner side `1`). -/
def outTable : BFOutTable where
  base := table
  side := ⟨side, by decide⟩
  outStart := outStart
  keyBterm := keyBterm
  outCode := outCode
  out_scan := out_scanCheck
  out_end := out_endCheck
  out_header := out_headerCheck
  out_start := by decide +kernel
  live := by decide +kernel

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF0eOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF0e table is a certified OUT table** (winner side `0`). -/
def outTable : BFOutTable where
  base := BFTable.bf0e
  side := ⟨side, by decide⟩
  outStart := outStart
  keyBterm := keyBterm
  outCode := outCode
  out_scan := out_scanCheck
  out_end := out_endCheck
  out_header := out_headerCheck
  out_start := by decide +kernel
  live := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF0oOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- OUT codes: ((phase), (D count, dig, insel, seg, tgt, ok)) ↦ table state. -/
def outCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool × ℕ × Bool × Bool) × ℕ) := BF.outCode

/-- **The BF0o machine table is the `BF` machine table.** -/
theorem tables_agree_e : Data.TablesAgree [] BF.data data :=
  tables_agree

/-- **The OUT symbol check** (the `BF` check, transferred). -/
theorem out_scanCheck :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  tables_agree_e.scanCheckB (Data.all_out_nil _) BF.out_scanCheck

theorem out_endCheck :
    data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true :=
  tables_agree_e.endScanCheckB (Data.all_out_nil _) BF.out_endCheck

theorem out_headerCheck : data.headerScanCheckB (outCodeOf outCode) outStart (ph0, oq0N) = true :=
  tables_agree_e.headerScanCheckB rfl BF.out_headerCheck

/-- **The BF0o table is a certified OUT table** (winner side `0`). -/
def outTable : BFOutTable where
  base := table
  side := ⟨side, by decide⟩
  outStart := outStart
  keyBterm := keyBterm
  outCode := outCode
  out_scan := out_scanCheck
  out_end := out_endCheck
  out_header := out_headerCheck
  out_start := by decide +kernel
  live := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.Fibres
section

set_option autoImplicit false

namespace Tile.Construction.Select.Fibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling (spell)

open Tile.Construction.Select.Select (Label PTile Data)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm DigitBF)

/-- The canonical class: the three duplicate even templates are identified. -/
def canon (c : ℕ) : ℕ :=
  if c = 277 then 226 else if c = 284 then 233 else if c = 285 then 234 else c

/-- `l` is a face label of some tile of the even stock of side `k`. -/
def StockLabel (k : Fin 4) (l : Label) : Prop :=
  ∃ s ∈ (Tile.Construction.Family.Select.evenData k).stock, ∃ e, s e = some l

/-- The installed glue of an even source label. -/
def rlab (k : Fin 4) (l : Label) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (spell k (false, l))

/-- **Carried codebook fact H0** (generated SELECT codebook, side `k`, even tables): every even
stock label spells into the side-`k` BF namespace. -/
def SpellNamespaced (k : Fin 4) : Prop :=
  ∀ l, StockLabel k l → DigitBF k (spell k (false, l))

/-- **Carried codebook fact H1** (stock form): two even stock labels with the same spelling have
the same canonical class and the same values. -/
def SpellInjCanon (k : Fin 4) : Prop :=
  ∀ l l', StockLabel k l → StockLabel k l' → spell k (false, l') = spell k (false, l) →
    canon l'.1 = canon l.1 ∧ l'.2 = l.2

end Tile.Construction.Select.Fibres



end

-- source: Tile.Construction.Select.ShapeFacts
section

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)

open Tile.Construction.Select.Fibres (canon)

open Tile.Construction.Select.BondGraph (shapeLen dirs)

/-- The four shapes. -/
def shapes : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The three station boundary faces: `LU`'s `-z`, the last slot's `+y` and `+z`. -/
def boundary (b : Bool) (j : ℕ) (f : Direction 3) : Bool :=
  (j == 0 && f == zm) || (j == shapeLen b - 1 && (f == yp || f == zp))

/-- After the choice. -/
def after (b : Bool) (j : ℕ) : Bool := if b then 5 ≤ j else 8 < j

/-- The canonical class of a face. -/
def cls (κ : Kind) (f : Direction 3) : Option ℕ := (κ.face f).map (fun x => canon x.1)

/-- The receiver-position check of one glued face `(A, j, y, f)`. -/
def recvOK (D : Data) (b : Bool) (j : ℕ) (y : Slot) (f : Direction 3) (c : ℕ) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun zj =>
    if cls zj.1.2.1 f.opposite = some (canon c) then
      decide (zj.1.1 = Tile.ATAM.nbr y.1 f) &&
        (!(after bb.1 zj.2) || after b j || (b == false && j == 8) ||
          (j == 4 && bb.1 == true && zj.2 == 5)) &&
        ((zj.1.2.1.face f.opposite).map Prod.snd == (y.2.1.face f).map Prod.snd)
    else true

/-- The receiver-position check over every non-boundary glued face. -/
def recvAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun yj => dirs.all fun f =>
    match yj.1.2.1.face f with
    | some (c, _) => boundary bb.1 yj.2 f || recvOK D bb.1 yj.2 yj.1 f c
    | none => true

/-- No extra receives a non-boundary glued face. -/
def extraAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun yj => dirs.all fun f =>
    match yj.1.2.1.face f with
    | some (c, _) => boundary bb.1 yj.2 f ||
        D.extras.all fun t => (t f.opposite).map (fun x => canon x.1) != some (canon c)
    | none => true

/-- The launch and head classes. -/
def launchAll (D : Data) : Bool :=
  (shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun zj =>
    (cls zj.1.2.1 zp != some 5 ||
      (zj.2 == shapeLen bb.1 - 1 && decide (zj.1.1 = pos 31 1 0))) &&
    (cls zj.1.2.1 zm != some 5 || (zj.2 == 0 && decide (zj.1.1 = pos (-1) 1 1))) &&
    (cls zj.1.2.1 ym != some 37)) &&
  (D.extras.all fun t =>
    (t zp).map (fun x => canon x.1) != some 5 && (t zm).map (fun x => canon x.1) != some 5 &&
    match t ym with
    | some (c, A) => c != 37 || (A.length == 1 && A.all (· < 4))
    | none => true)

/-- Position ranges. -/
def posAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).all fun z =>
    decide (-1 ≤ z.1 0) && decide (z.1 0 ≤ 31) && decide (-1 ≤ z.1 1) && decide (z.1 1 ≤ 19) &&
      decide (0 ≤ z.1 2) && decide (z.1 2 ≤ 7) &&
      (decide (z.1 0 ≠ -1) || decide (z.1 = pos (-1) 1 1)) &&
      decide (z.1 ≠ pos 31 1 1) && decide (z.1 ≠ pos 31 2 0)

/-- The commit, its parents, the fork and the read-one choice. -/
def commitAll (i : Fin 4) (D : Data) : Bool :=
  ([false, true].all fun bp =>
    ((D.slots false bp)[8]?.any fun z => decide (z.1 = pos 0 (-1) 0) &&
      decide (z.2.1 = Tile.Construction.Native.SelectClassifier.commitKind i false bp)) &&
    ((D.slots false bp)[7]?.any fun z => decide (z.1 = pos 1 (-1) 0)) &&
    ((D.slots false bp)[9]?.any fun z => decide (z.1 = pos 0 (-1) 1))) &&
  (shapes.all fun bb => (D.slots bb.1 bb.2)[4]?.any fun z => decide (z.1 = pos 2 1 0)) &&
  ([false, true].all fun bp =>
    (D.slots true bp)[5]?.any fun z => decide (z.1 = pos 2 2 0))

/-- The first ten points of an even station polyline, read off its reader corners
(`Tile.Construction.Passes.Cbp.Level.Boxes.readerCorners`): the launch cell, the read fork at index
`4`, the read branch, the commit `(0, y, 0)` at index `8` and the first store cell above it. -/
def readerPts : Bool → List Tile.Geometry.Segments.Pt
  | false => [(-1, 1, 1), (0, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, 0, 0), (1, 0, 0),
      (1, -1, 0), (0, -1, 0), (0, -1, 1)]
  | true => [(-1, 1, 1), (0, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, 2, 0), (1, 2, 0),
      (1, 3, 0), (0, 3, 0), (0, 3, 1)]

end Tile.Construction.Select.ShapeFacts



end


