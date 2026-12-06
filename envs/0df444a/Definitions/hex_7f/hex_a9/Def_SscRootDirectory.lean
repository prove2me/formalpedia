-- Prove2me | Definitions.hex_7f.hex_a9.Def_SscRootDirectory
-- name    : SscRootDirectory
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:58.281554+00:00
-- url     : https://prove2.me/theorems/7fa9dc27-0753-5c6e-af20-d2e7ad8ec049
-- title:
--   Original network to indexed port directory
-- statement:
--   Parses the external input into an indexed directory of both sides, preserving vertex identities and the order of every port list.

import Definitions.hex_2f.hex_50.Def_SscSourceDirectory
import Definitions.hex_4c.hex_1f.Def_SscRootFrame
import Definitions.hex_28.hex_8e.Def_SscEndpointMachine

namespace Ssc.D1.RootDirectory

open WordCode WordCode.WordFunction WordCode.WordProcedure WordCode.WordRecords PortDirectory SourceDirectory

theorem sideExact {v e} (b : Bool) (ps : Fin v→List (Fin e)) (desc : Fin v→List Bool) (tail : List Bool) :
    let vs := RootInput.descriptors (List.finRange v) ps desc
    indexedSide b (OriginalRows.stream vs tail) v=side ps (fun j=>entryTag b j.val) := by
  let vs := RootInput.descriptors (List.finRange v) ps desc
  let raw := OriginalRows.stream vs tail
  have length : vs.length=v := by simp [vs,RootInput.descriptors]
  change arrayWords v _=packed _
  apply arrayEq
  intro i
  have ok : i.val<vs.length := length.symm ▸ i.isLt
  have rowAt : vs[i.val]=((ps i).map Fin.val,desc i) := by simp [vs,RootInput.descriptors]
  have row := afterRows vs tail i.val ok.le
  rw [List.drop_eq_getElem_cons ok] at row
  change rowsFrom raw i.val=OriginalRows.raw vs[i.val] (OriginalRows.stream (vs.drop (i.val+1)) tail) at row
  rw [rowAt] at row
  change framed (sourcePorts (rowsFrom raw i.val)) (entryTag b i.val)=_
  rw [row,exactPorts]
  rfl

def headerField (i : Fin 12) := exportWord (n:=1) (t:=11) RootInput.header i
def field (raw : List Bool) (i : Fin 12) := (headerField i).eval ![raw]

def getField {n} {f : Store n→List Bool} (i : Fin 12) (F : Routine f) : Routine (fun s=>field (f s) i) :=
  one (checked (headerField i)) F

def directory (x : List Bool) :=
  let rows := field x 0
  let l := (field x 4).length
  let r := (field x 5).length
  let e := (field x 6).length
  envelope e l r (indexedSide false rows l) (indexedSide true (rowsFrom rows l) r)

noncomputable def assemble {n} {f : Store n→List Bool} (F : Routine f) : Routine (fun s=>directory (f s)) :=
  let rows := getField 0 F
  let l := size (getField 4 F)
  let r := size (getField 5 F)
  let e := size (getField 6 F)
  let left := readSide false rows l
  let right := readSide true (skipRows rows l) r
  framedWord e (framedWord l (framedWord r (framedWord left right)))

def original (I : D1.Input) :=
  envelope I.edges I.left I.right
    (side I.leftPort (fun i=>entryTag false i.val)) (side I.rightPort (fun i=>entryTag true i.val))

theorem fields (I : D1.Input) :
    let x := (encode I).flatMap symbolBits
    let left := RootInput.leftRows I
    let right := RootInput.rightRows I
    field x 0=OriginalRows.stream left (OriginalRows.stream right []) ∧ (field x 1).length=I.s ∧
      (field x 4).length=I.left ∧ (field x 5).length=I.right ∧ (field x 6).length=I.edges := by
  let x := (encode I).flatMap symbolBits
  let s := WordProcedure.initial 11 (![x] : Store 1)
  have eq := RootInput.headerResult s I.s I.prec I.ell I.left I.right I.edges _ (RootInput.original I)
  have out (j : Fin 12) : field x j=RootInput.fields s I.s I.prec I.ell I.left I.right I.edges
      (OriginalRows.stream (RootInput.leftRows I) (OriginalRows.stream (RootInput.rightRows I) [])) j := congrFun eq j
  exact ⟨out 0,(congrArg List.length (out 1)).trans List.length_replicate,
    (congrArg List.length (out 4)).trans List.length_replicate,(congrArg List.length (out 5)).trans List.length_replicate,
    (congrArg List.length (out 6)).trans List.length_replicate⟩

theorem result (I : D1.Input) : directory ((encode I).flatMap symbolBits)=original I := by
  let source := (encode I).flatMap symbolBits
  let L := RootInput.leftRows I
  let R := RootInput.rightRows I
  have len : L.length=I.left := by simp [L,RootInput.leftRows,RootInput.descriptors]
  have read := fields I
  have skip : rowsFrom (OriginalRows.stream L (OriginalRows.stream R [])) I.left=OriginalRows.stream R [] := by
    rw [afterRows L _ I.left len.ge,List.drop_of_length_le len.le]; rfl
  have r := sideExact true I.rightPort I.rightDescription []
  have l := sideExact false I.leftPort I.leftDescription (OriginalRows.stream R [])
  dsimp only [directory]
  rw [read.1,read.2.2.1,read.2.2.2.1,read.2.2.2.2,skip]
  exact congrArg₂ (envelope I.edges I.left I.right) l r

end Ssc.D1.RootDirectory


