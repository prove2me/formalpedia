-- Prove2me | Definitions.hex_1f.hex_14.Def_SscParsingPrimitives
-- name    : SscParsingPrimitives
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:06.436974+00:00
-- url     : https://prove2.me/theorems/1f14976b-4693-5bec-92e3-47630c11ab80
-- title:
--   Register operations for packet addresses
-- statement:
--   The word routines provide the numeric field and remaining stream after a unary index, and return the selected argument bit with a false default.

import Definitions.hex_60.hex_fc.Def_SscPackedNat
import Definitions.hex_b3.hex_32.Def_SscWordPlan
import Definitions.hex_f0.hex_5b.Def_SscKernelIterations

namespace Ssc.WordCode.BinaryWord

open Block Resources

def parseSlots : Fin 3 ↪ Fin 5 := ⟨![0,2,3],by decide⟩
def parseNat := Allocation.place parseSlots PackedNat.program

theorem parseWords (s : Store 5) :
    parseNat.proc.result s 0=(PackedNat.split (s 0)).2 ∧ parseNat.proc.result s 2=List.replicate (PackedNat.split (s 0)).1 true := by
  have at_ (j : Fin 3) : parseNat.proc.result s (parseSlots j)=PackedNat.program.proc.result (s ∘ parseSlots) j :=
    Allocation.atPort _ _ _ _
  have h := PackedNat.run (s ∘ parseSlots)
  exact ⟨(at_ 0).trans h.1,(at_ 1).trans h.2.1⟩

def unaryValue : Primitive := ⟨parseNat,fun x _=>List.replicate (PackedNat.split x).1 true,
  Allocation.polynomial parseSlots PackedNat.polynomial,fun s=>(parseWords s).2⟩

def unaryRest : Primitive :=
  ⟨seq parseNat (assign 2 0),fun x _=>(PackedNat.split x).2,
  poly_seq (Allocation.polynomial parseSlots PackedNat.polynomial) (assign_poly _ _),fun s=>by
    simpa only [seq,Proc.seq_result,assign,Proc.assign_result,Function.update_self] using (parseWords s).1⟩

def atIndex : Primitive where
  code := seq WordChunk.program (WordArithmetic.select 0 (storeBit 2))
  eval x y := [x[y.length]?.getD false]
  polynomial := poly_seq WordChunk.polynomial (WordArithmetic.selectPoly _ _ (fun z=>bit_poly _ z))
  correct s := by
    let a := WordChunk.program.proc.result s
    have read : a 0=(s 0).drop (s 1).length := (WordChunk.run s).2.1
    have bit : (a 0).headD false=(s 0)[(s 1).length]?.getD false := by
      rw [read]; simp [List.headD_eq_head?_getD,List.head?_drop]
    change (WordArithmetic.select 0 (storeBit 2)).proc.result a 2=_
    rw [←bit]
    cases h : a 0 with
    | nil => simp [WordArithmetic.select,branch,Proc.choose,h,storeBit,seq,clear,push]
    | cons b bs => cases b <;> simp [WordArithmetic.select,branch,Proc.choose,h,storeBit,seq,clear,push]

theorem valueStable : Stable unaryValue.code := Allocation.growth parseSlots PackedNat.stable
theorem restStable : Stable unaryRest.code := growth_seq valueStable (assign_stable _ _)
theorem indexStable : Stable atIndex.code := growth_seq WordChunk.stable (WordArithmetic.selectGrowth _ _ (fun b=>bit_stable _ b))
theorem dropStable : Stable drop.code := growth_seq WordChunk.stable (assign_stable _ _)

end Ssc.WordCode.BinaryWord

namespace Ssc.D1.WordPlan

open WordCode WordCode.Block WordCode.Resources WordRing CoefficientProgram

theorem bitsStable {v} (K : Kernel v) (b : BinaryWord.Primitive) (stable : Stable b.code) (z x y : Reg) :
    Stable (call K (.bits b z x y)) :=
  growth_seq (assign_stable _ _) (growth_seq (assign_stable _ _) (growth_seq (Allocation.growth _ stable)
    (growth_seq (assign_stable _ _) stable_skip)))

end Ssc.D1.WordPlan


