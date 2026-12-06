-- Prove2me | Definitions.hex_67.hex_bc.Def_SscFrameHeader
-- name    : SscFrameHeader
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:39.02794+00:00
-- url     : https://prove2.me/theorems/67bc839c-df51-5f50-88c6-02f9cf9edc55
-- title:
--   Network frame header
-- statement:
--   Read the edge count and both vertex counts from the serialized graph.

import Definitions.hex_20.hex_9c.Def_SscPacketHead

namespace Ssc.D1.FrameHeader

open WordCode WordCode.Block WordCode.Resources

def edges : Fin 3 ↪ Fin 8 := ⟨![0,1,7],by decide⟩
def left : Fin 3 ↪ Fin 8 := ⟨![0,2,7],by decide⟩
def right : Fin 3 ↪ Fin 8 := ⟨![0,3,7],by decide⟩
def bits : Fin 5 ↪ Fin 8 := ⟨![1,5,4,6,7],by decide⟩
def lengths := seq (PortGather.field edges) (seq (PortGather.field left) (PortGather.field right))
def finish := seq (append (2:Fin 8) 3) (Allocation.place bits BinaryWord.zeros.code)
def program := seq lengths finish

theorem poly : Poly program := poly_seq (poly_seq (Allocation.polynomial _ PackedNat.polynomial)
  (poly_seq (Allocation.polynomial _ PackedNat.polynomial) (Allocation.polynomial _ PackedNat.polynomial)))
  (poly_seq (append_poly _ _) (Allocation.polynomial _ BinaryWord.zeros.polynomial))

private theorem parse (e : Fin 3 ↪ Fin 8) (s : Store 8) (n : ℕ) (tail : List Bool)
    (raw : s (e 0)=TapeCodec.natural.write n++tail) :
    let t := (PortGather.field e).proc.result s
    t (e 0)=tail ∧ t (e 1)=List.replicate n true := by
  have a := PortGather.readField e s
  have h : PackedNat.split (s (e 0))=(n,tail) := by simp [raw,TapeCodec.natural,List.append_assoc,PackedNat.splitCode]
  rw [h] at a; exact ⟨a.1,a.2.1⟩

theorem run (e l r : ℕ) (rest : List Bool) (s : Store 8)
    (raw : s 0=TapeCodec.natural.write e++(TapeCodec.natural.write l++(TapeCodec.natural.write r++rest))) :
    let t := program.proc.result s
    t 0=rest ∧ t 2=List.replicate (l+r) true ∧ t 4=List.replicate e false := by
  let a := (PortGather.field edges).proc.result s
  let b := (PortGather.field left).proc.result a
  let c := (PortGather.field right).proc.result b
  let z := (append (2:Fin 8) 3).proc.result c
  have ⟨srcA,nE⟩ := parse edges s e _ raw
  have ⟨srcB,nL⟩ := parse left a l _ srcA
  have ⟨srcC,nR⟩ := parse right b r rest srcB
  have src : z 0=rest := ((append (2:Fin 8) 3).frame 0 (by decide) c).trans srcC
  have n1 : z 1=List.replicate e true := ((append (2:Fin 8) 3).frame 1 (by decide) c).trans
    (((PortGather.field right).frame 1 (by decide) b).trans (((PortGather.field left).frame 1 (by decide) a).trans nE))
  have n2 : c 2=List.replicate l true := ((PortGather.field right).frame 2 (by decide) b).trans nL
  have n3 : c 3=List.replicate r true := nR
  have sum : z 2=List.replicate (l+r) true := by
    change Function.update c (2:Fin 8) (c 2++c 3) 2=_
    rw [Function.update_self,n2,n3,List.replicate_add]
  let zz := BinaryWord.zeros.code.proc.result (z ∘ bits)
  have output : zz 2=List.replicate (z 1).length false := BinaryWord.zeros.correct _
  rw [n1,List.length_replicate] at output
  exact ⟨(Allocation.away bits z zz 0 (by decide)).trans src,(Allocation.away bits z zz 2 (by decide)).trans sum,
    (Allocation.atPort bits z zz 2).trans output⟩

end Ssc.D1.FrameHeader


