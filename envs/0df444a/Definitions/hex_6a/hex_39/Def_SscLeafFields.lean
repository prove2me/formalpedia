-- Prove2me | Definitions.hex_6a.hex_39.Def_SscLeafFields
-- name    : SscLeafFields
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:15.193987+00:00
-- url     : https://prove2.me/theorems/6a39b690-ca10-5f59-a38f-b36362ea084d
-- title:
--   Leaf frame initialization
-- statement:
--   Set up the leaf fields from the frame header, modulus, orders and precision.

import Definitions.hex_67.hex_bc.Def_SscFrameHeader
import Definitions.hex_26.hex_83.Def_SscGraphRows
import Definitions.hex_66.hex_29.Def_SscWiring

namespace Ssc.D1.LeafFields

open WordCode WordCode.Block WordCode.Resources

def view := (WordSequence.port 12).trans PacketHead.words
def source : Fin 3 ↪ Fin 32 := ⟨![8,10,9],by decide⟩
def wires : List (Fin 12×Fin 3) := [(0,0),(1,1),(2,2)]
def stage := Allocation.place PacketHead.first FrameHeader.program
def init := Wiring.program view source wires
def prepare := seq stage (seq init (Allocation.place PacketHead.words TowerWords.program))

theorem poly : Poly prepare := poly_seq (Allocation.polynomial _ FrameHeader.poly)
  (poly_seq (Wiring.poly _ _ _) (Allocation.polynomial _ TowerWords.polynomial))

structure Fields (n count : ℕ) (rows modulus : List Bool) (q ell : ℕ) (s : Store 32) : Prop where
  stream : s 0=rows
  countWord : s 2=List.replicate count true
  start : s 4=List.replicate n false
  tower : TowerWords.Ready modulus q ell (s ∘ view)

attribute [local irreducible] TowerWords.program FrameHeader.program

set_option maxRecDepth 4096

private theorem separate (i : Fin 12) (j : Fin 3) : view i≠source j := by
  have h : ∀ i : Fin 12,∀ j : Fin 3,view i≠source j := by decide
  exact h i j

theorem run (n l r : ℕ) (rows : List Bool) (s : Store 32)
    (raw : s 0=TapeCodec.natural.write n++(TapeCodec.natural.write l++(TapeCodec.natural.write r++rows))) :
    Fields n (l+r) rows (s 8) (s 10).length (s 9).length (prepare.proc.result s) := by
  let a := stage.proc.result s
  let b := init.proc.result a
  let c := (Allocation.place PacketHead.words TowerWords.program).proc.result b
  have data := FrameHeader.run n l r rows (s ∘ PacketHead.first) raw
  have at_ (i : Fin 8) : a (PacketHead.first i)=FrameHeader.program.proc.result (s ∘ PacketHead.first) i := Allocation.atPort _ _ _ _
  have away (i : Fin 32) (ne : ¬∃j,PacketHead.first j=i) : a i=s i :=
    Allocation.away PacketHead.first s (FrameHeader.program.proc.result (s ∘ PacketHead.first)) i ne
  have copy (i : Fin 12) (j : Fin 3) (hw : Wiring.lookup i wires=some j) : b (view i)=a (source j) := Wiring.routed view source separate wires a hw
  have p : b (view 1)=s 10 := (copy 1 1 rfl).trans (away 10 (by decide))
  have ex : b (view 0)=s 8 := (copy 0 0 rfl).trans (away 8 (by decide))
  have ord : b (view 2)=s 9 := (copy 2 2 rfl).trans (away 9 (by decide))
  have eq : c ∘ view=TowerWords.program.proc.result (b ∘ PacketHead.words) ∘ WordSequence.port 12 := by
    funext j; exact Allocation.atPort PacketHead.words b _ _
  have tower := TowerWords.run (b ∘ PacketHead.words)
  change TowerWords.Ready (b (view 0)) (b (view 1)).length (b (view 2)).length _ at tower
  rw [p,ex,ord] at tower
  have current (j : Fin 32) (far : ¬∃i,PacketHead.words i=j) : c j=a j := by
    apply (Allocation.away PacketHead.words b (TowerWords.program.proc.result (b ∘ PacketHead.words)) j far).trans
    exact Wiring.away view source wires j (fun i e=>far ⟨WordSequence.port 12 i,e⟩) a
  change Fields n (l+r) rows (s 8) (s 10).length (s 9).length c
  exact ⟨(current 0 (by decide)).trans ((at_ 0).trans data.1),(current 2 (by decide)).trans ((at_ 2).trans data.2.1),
    (current 4 (by decide)).trans ((at_ 4).trans data.2.2),eq ▸ tower⟩

theorem saved (s : Store 32) (j : Fin 32) (small : ¬∃i,PacketHead.first i=j) (large : ¬∃i,PacketHead.words i=j) :
    prepare.proc.result s j=s j := by
  let a := stage.proc.result s
  let b := init.proc.result a
  exact (Allocation.away PacketHead.words b (TowerWords.program.proc.result (b ∘ PacketHead.words)) j large).trans
    ((Wiring.away view source wires j (fun i eq=>large ⟨WordSequence.port 12 i,eq⟩) a).trans
    (Allocation.away PacketHead.first s (FrameHeader.program.proc.result (s ∘ PacketHead.first)) j small))

end Ssc.D1.LeafFields


