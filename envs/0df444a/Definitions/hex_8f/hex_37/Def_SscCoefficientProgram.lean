-- Prove2me | Definitions.hex_8f.hex_37.Def_SscCoefficientProgram
-- name    : SscCoefficientProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:47.223448+00:00
-- url     : https://prove2.me/theorems/8f3727ca-3600-5132-95ee-8a16b316fb37
-- title:
--   Applying a scalar operation to streamed coefficients
-- statement:
--   A polynomial-time program reads pairs of coefficients of the specified width, calls an arithmetic routine and appends one resulting field.

import Definitions.hex_d8.hex_67.Def_SscWordAllocation
import Definitions.hex_08.hex_36.Def_SscWordChunk
import Definitions.hex_34.hex_e9.Def_SscScalarMachine
import Definitions.hex_bb.hex_57.Def_SscChunkResources

namespace Ssc.D1.CoefficientProgram

open WordCode WordCode.Block WordCode.Resources WordRing

def internal (v : ℕ) := (Fin.castAddEmb 32 : Fin v ↪ Fin (v+32))
def localPort (v : ℕ) := (Fin.natAddEmb v : Fin 32 ↪ Fin (v+32))
abbrev Word (v : ℕ) := Block (v+32)

@[simp] theorem local_inj {v} {i j : Fin 32} : localPort v i=localPort v j ↔ i=j := (localPort v).injective.eq_iff
@[simp] theorem internal_inj {v} {i j : Fin v} : internal v i=internal v j ↔ i=j := (internal v).injective.eq_iff
@[simp] theorem separate {v} (i : Fin v) (j : Fin 32) : internal v i≠localPort v j := by
  intro eq; have n := congrArg Fin.val eq; change i.val=v+j.val at n; omega
@[simp] theorem separate' {v} (j : Fin 32) (i : Fin v) : localPort v j≠internal v i := (separate i j).symm

inductive Field | left | right | answer
  deriving DecidableEq

def srcSlot : Field → Fin 32
  | .left => 6 | .right => 7 | .answer => 13

def dstSlot : Field → Fin 32
  | .left => 8 | .right => 9 | .answer => 8

def chunkMap (d : Field) : Fin 5 ↪ Fin 32 :=
  ⟨![srcSlot d,3,dstSlot d,11,12],by cases d <;> decide⟩

def readField (v : ℕ) (d : Field) : Word v := Allocation.place ((chunkMap d).trans (localPort v)) WordChunk.program

theorem readWrites (v : ℕ) (d : Field) : (readField v d).writes =
    {localPort v (srcSlot d),localPort v (dstSlot d),localPort v 11,localPort v 12} := by
  have footprint : WordChunk.program.writes={0,2,3,4} := by decide
  simp only [readField,Allocation.place,footprint,Finset.map_insert,Finset.map_singleton]
  rfl

theorem externalSafe {v} (b : Block v) (j : Fin 32) : localPort v j∉(Allocation.place (internal v) b).writes := by
  intro h
  obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
  exact separate i j eq

theorem readResult {v} (d : Field) (s : Store (v+32)) :
    let t := (readField v d).proc.result s
    let x := s (localPort v (srcSlot d))
    let n := (s (localPort v 3)).length
    t (localPort v (dstSlot d))=WordChunk.padded n x ∧ t (localPort v (srcSlot d))=x.drop n := by
  let e := (chunkMap d).trans (localPort v)
  let a := s ∘ e
  have eq (i : Fin 5) : (readField v d).proc.result s (e i)=WordChunk.program.proc.result a i :=
    Allocation.atPort e s _ i
  have h := WordChunk.run a
  exact ⟨(eq WordChunk.dst).trans h.1,(eq WordChunk.src).trans h.2.1⟩

def load {v} (K : Kernel v) : Word v := series [readField v .left,readField v .right,
  assign (internal v K.left) (localPort v 8),assign (internal v K.right) (localPort v 9)]

def invoke {v} (K : Kernel v) (op : WordRing.Op) : Word v :=
  seq (load K) (Allocation.place (internal v) (K.code op))

def extract {v} (K : Kernel v) : Word v :=
  seq (assign (localPort v 13) (internal v K.output)) (readField v .answer)

def harvest {v} (K : Kernel v) (op : WordRing.Op) : Word v := seq (invoke K op) (extract K)

def round {v} (K : Kernel v) (op : WordRing.Op) : Word v := seq (harvest K op) (append (localPort v 2) (localPort v 8))

theorem harvestFree {v} (K : Kernel v) (op : WordRing.Op) (j : Fin 32)
    (a : j≠6) (b : j≠7) (c : j≠8) (d : j≠9) (e : j≠11) (f : j≠12) (h : j≠13) :
    localPort v j∉(harvest K op).writes := by
  simp [harvest,invoke,load,extract,seq,series,skip,assign,readWrites,srcSlot,dstSlot,externalSafe,a,b,c,d,e,f,h]

theorem roundFree {v} (K : Kernel v) (op : WordRing.Op) (j : Fin 32)
    (res : j≠2) (a : j≠6) (b : j≠7) (c : j≠8) (d : j≠9) (e : j≠11) (f : j≠12) (h : j≠13) :
    localPort v j∉(round K op).writes := by simp [round,seq,append,harvestFree K op j a b c d e f h,res]

theorem roundSafe {v} (K : Kernel v) (op : WordRing.Op) : localPort v 10∉(round K op).writes :=
  roundFree _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem readPoly (v : ℕ) (d : Field) : Poly (readField v d) := Allocation.polynomial _ WordChunk.polynomial
theorem readStable (v : ℕ) (d : Field) : Stable (readField v d) := Allocation.growth _ WordChunk.stable

theorem harvestPoly {v} (K : Kernel v) (op : WordRing.Op) : Poly (harvest K op) :=
  poly_seq (poly_seq (poly_seq (readPoly _ _) (poly_seq (readPoly _ _) (poly_seq (assign_poly _ _)
    (poly_seq (assign_poly _ _) poly_skip)))) (Allocation.polynomial _ (K.time op)))
    (poly_seq (assign_poly _ _) (readPoly _ _))

theorem harvestStable {v} (K : Kernel v) (op : WordRing.Op) : Stable (harvest K op) :=
  growth_seq (growth_seq (growth_seq (readStable _ _) (growth_seq (readStable _ _) (growth_seq (assign_stable _ _)
    (growth_seq (assign_stable _ _) stable_skip)))) (Allocation.growth _ (K.space op)))
    (growth_seq (assign_stable _ _) (readStable _ _))

theorem harvestedLength {v} (K : Kernel v) (op : WordRing.Op) (s : Store (v+32)) :
    ((harvest K op).proc.result s (localPort v 8)).length=(s (localPort v 3)).length := by
  let t := (invoke K op).proc.result s
  let a := (assign (localPort v 13) (internal v K.output)).proc.result t
  have good : localPort v 3∉(invoke K op).writes := by
    simp (disch := decide) [invoke,load,seq,series,assign,skip,readWrites,srcSlot,dstSlot,externalSafe] <;> decide
  have keep : a (localPort v 3)=s (localPort v 3) :=
    ((assign (localPort v 13) (internal v K.output)).frame _ (by simp [assign]) t).trans ((invoke K op).frame _ good s)
  have h := (readResult Field.answer a).1
  change (readField v .answer).proc.result a (localPort v 8)=_ at h
  change ((readField v .answer).proc.result a (localPort v 8)).length=_
  rw [h,WordChunk.length,keep]

theorem roundGrowth {v} (K : Kernel v) (op : WordRing.Op) : ChunkGrowth (round K op) (localPort v 3) := by
  intro n s hn hs
  let t := (harvest K op).proc.result s
  have fit : Fits t n := harvestStable K op n s hn hs
  have size : (t (localPort v 8)).length=(s (localPort v 3)).length := harvestedLength K op s
  change Fits (Function.update t (localPort v 2) (t (localPort v 2)++t (localPort v 8))) _
  apply fits_update (fits_mono fit (by omega))
  rw [List.length_append,size]
  exact Nat.add_le_add_right (fit _) _

def mapFields {v} (K : Kernel v) (op : WordRing.Op) : Word v := times (localPort v 10) (round K op) (roundSafe K op)

theorem mapPoly {v} (K : Kernel v) (op : WordRing.Op) : Poly (mapFields K op) :=
  poly_count_chunks _ _ (roundSafe K op) _ ((localPort v).injective.ne (by decide : (3:Fin 32)≠10))
    ((round K op).frame _ (roundFree K op 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))
    (poly_seq (harvestPoly K op) (append_poly _ _)) (roundGrowth K op)

end Ssc.D1.CoefficientProgram


