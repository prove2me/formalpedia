-- Prove2me | Definitions.hex_20.hex_9c.Def_SscPacketHead
-- name    : SscPacketHead
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:13.054074+00:00
-- url     : https://prove2.me/theorems/209c45e0-6e32-5466-826f-5386b84d32d7
-- title:
--   Read a packet vertex header
-- statement:
--   Read the incident edges, extract the assigned bits and decode the creation precision and mode count.

import Definitions.hex_33.hex_e5.Def_SscTowerWords
import Definitions.hex_94.hex_82.Def_SscPortGatherBounds
import Definitions.hex_b9.hex_2b.Def_SscVertexRecords

namespace Ssc.D1.PacketHead

open WordCode WordCode.Block WordCode.Resources

def birth : Fin 3 ↪ Fin 8 := ⟨![0,3,7],by decide⟩
def modes : Fin 3 ↪ Fin 8 := ⟨![0,4,7],by decide⟩
def parse : Block 8 := seq (Block.tail 0) (seq (PortGather.field birth) (PortGather.field modes))
def small := seq PortGather.program parse
def first : Fin 8 ↪ Fin 32 := Fin.castAddEmb 24
def words : Fin 17 ↪ Fin 32 := (Fin.natAddEmb 12).trans (Fin.castAddEmb 3)
def word (i : Fin 12) := words (WordSequence.port 12 i)
def loadWords : Block 32 := series [assign (word 0) 8,assign (word 1) 3,assign (word 2) 9]
def front := seq (Allocation.place first small) loadWords
def prepare := seq front (Allocation.place words TowerWords.program)

theorem poly : Poly prepare := poly_seq (poly_seq (Allocation.polynomial first (poly_seq PortGather.polynomial
  (poly_seq (tail_poly _) (poly_seq (Allocation.polynomial _ PackedNat.polynomial) (Allocation.polynomial _ PackedNat.polynomial)))))
  (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) (poly_seq (assign_poly _ _) poly_skip))))
  (Allocation.polynomial words TowerWords.polynomial)

theorem parsed (p m : ℕ) (payload : List Bool) (s : Store 8)
    (key : s 0=true::(TapeCodec.natural.write p++(TapeCodec.natural.write m++payload))) :
    let t := parse.proc.result s
    t 0=payload ∧ t 3=List.replicate p true ∧ t 4=List.replicate m true ∧ t 2=s 2 ∧ t 1=s 1 := by
  let a := (Block.tail (0:Fin 8)).proc.result s
  let b := (PortGather.field birth).proc.result a
  let t := (PortGather.field modes).proc.result b
  have u : a 0=TapeCodec.natural.write p++(TapeCodec.natural.write m++payload) := by simp [a,Block.tail,key]
  have pre : PackedNat.split (a 0)=(p,TapeCodec.natural.write m++payload) := by simp [u,TapeCodec.natural,List.append_assoc,PackedNat.splitCode]
  obtain ⟨src,a3,_⟩ := PortGather.readField birth a
  change b 0=(PackedNat.split (a 0)).2 at src
  change b 3=List.replicate (PackedNat.split (a 0)).1 true at a3
  rw [pre] at src a3
  have nxt : PackedNat.split (b 0)=(m,payload) := by simp [src,TapeCodec.natural,List.append_assoc,PackedNat.splitCode]
  obtain ⟨rest,cnt,_⟩ := PortGather.readField modes b
  change t 0=(PackedNat.split (b 0)).2 at rest
  change t 4=List.replicate (PackedNat.split (b 0)).1 true at cnt
  rw [nxt] at rest cnt
  exact ⟨rest,((PortGather.field modes).frame 3 (by decide) b).trans a3,cnt,parse.frame 2 (by decide) s,parse.frame 1 (by decide) s⟩

structure Header (raw bits payload : List Bool) (p m q ell : ℕ) (t : Store 32) : Prop where
  cursor : t 0=payload
  arguments : t 2=bits
  modes : t 4=List.replicate m true
  nextWidth : (t 10).length=q
  config : TowerWords.Ready raw p ell (t ∘ word)

attribute [local irreducible] PortGather.program TowerWords.program PackedNat.program

set_option maxRecDepth 8192 in
theorem header (d k l r e p m : ℕ) (T : PacketTable (SampleBlock d k p) m) (ports : List (Fin e)) (x : Fin e→Bool)
    (tail : List Bool) (s : Store 32)
    (gather : PortGather.program.proc.result (s ∘ first) 0=(VertexRecord.packet (l:=l) (r:=r) p m T).write++tail ∧
      PortGather.program.proc.result (s ∘ first) 2=ports.map x) :
    Header (s 8) (ports.map x) ((TapeCodec.packet (TapeCodec.block d k p) m).write T++tail) p m (s 10).length (s 9).length
      (prepare.proc.result s) := by
  let payload := (TapeCodec.packet (TapeCodec.block d k p) m).write T++tail
  let a := PortGather.program.proc.result (s ∘ first)
  have tag : a 0=true::(TapeCodec.natural.write p++(TapeCodec.natural.write m++payload)) := by
    simpa only [VertexRecord.write,List.cons_append,List.append_assoc,payload] using gather.1
  obtain ⟨cur,pn,mn,args,_⟩ := parsed p m payload a tag
  let u := (Allocation.place first small).proc.result s
  let b := loadWords.proc.result u
  let t := (Allocation.place words TowerWords.program).proc.result b
  have at_ (i : Fin 8) : u (first i)=parse.proc.result a i := Allocation.atPort first s _ i
  have off (j : Fin 32) (h : ¬∃i,first i=j) : u j=s j := Allocation.away first s _ j h
  have b8 : u 8=s 8 := off 8 (by decide)
  have b9 : u 9=s 9 := off 9 (by decide)
  have b10 : u 10=s 10 := off 10 (by decide)
  have bp : u 3=List.replicate p true := (at_ 3).trans pn
  have inputs : b (word 0)=u 8 ∧ b (word 1)=u 3 ∧ b (word 2)=u 9 := by
    simp (disch := decide) [b,loadWords,series,seq,assign,skip,Function.update_apply]
  have applied := TowerWords.run (b ∘ words)
  have eq : t ∘ word=(TowerWords.program.proc.result (b ∘ words)) ∘ WordSequence.port 12 := by
    funext j; exact Allocation.atPort words b _ _
  have got : TowerWords.Ready (s 8) p (s 9).length (t ∘ word) := by
    change TowerWords.Ready (b (word 0)) (b (word 1)).length (b (word 2)).length _ at applied
    rw [inputs.1,inputs.2.1,inputs.2.2,b8,bp,b9,List.length_replicate] at applied
    rw [eq]; exact applied
  have untouched (j : Fin 32) (far : ¬∃i,words i=j) (keep : j∉loadWords.writes) : t j=u j :=
    (Allocation.away words b _ j far).trans (loadWords.frame j keep u)
  change Header (s 8) (ports.map x) payload p m (s 10).length (s 9).length t
  exact ⟨(untouched 0 (by decide) (by decide)).trans ((at_ 0).trans cur),
    (untouched 2 (by decide) (by decide)).trans ((at_ 2).trans (args.trans gather.2)),
    (untouched 4 (by decide) (by decide)).trans ((at_ 4).trans mn),
    congrArg List.length ((untouched 10 (by decide) (by decide)).trans b10),got⟩

end Ssc.D1.PacketHead


