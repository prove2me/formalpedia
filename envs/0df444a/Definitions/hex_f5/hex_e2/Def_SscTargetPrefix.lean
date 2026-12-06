-- Prove2me | Definitions.hex_f5.hex_e2.Def_SscTargetPrefix
-- name    : SscTargetPrefix
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:22.58373+00:00
-- url     : https://prove2.me/theorems/f5e2cc65-cf61-5587-a615-572e0ad77c1d
-- title:
--   Read a packet target
-- statement:
--   The parser separates the exact target prefix from the remainder.

import Definitions.hex_be.hex_8b.Def_SscTargetDebitRun
import Definitions.hex_08.hex_36.Def_SscWordChunk

namespace Ssc.WordCode.TargetPrefix

open Block Resources

def fieldSlots : Fin 3 ↪ Fin 10 := ⟨![0,4,5],by decide⟩
def skipField := Allocation.place fieldSlots PackedNat.program
def skipAll := times (1:Fin 10) skipField
def sliceSlots : Fin 5 ↪ Fin 10 := ⟨![6,0,7,8,9],by decide⟩
def slice := Allocation.place sliceSlots WordChunk.program
def backwards : Block 10 := seq (clear 6) (moveRev 3 6)
def restore : Block 10 := seq (clear 2) (moveRev 6 2)
def program : Block 10 := series [assign 3 0,skipAll,backwards,slice,restore]

theorem polynomial : Poly program := by
  have p : Poly skipAll := times_poly _ _ (by decide) (Allocation.polynomial _ PackedNat.polynomial) (Allocation.growth _ PackedNat.stable)
  exact poly_seq (assign_poly _ _) (poly_seq p (poly_seq (poly_seq (clear_poly _) (move_poly _ _ _))
    (poly_seq (Allocation.polynomial _ WordChunk.polynomial) (poly_seq (poly_seq (clear_poly _) (move_poly _ _ _)) poly_skip))))

theorem skipped (xs : List ℕ) (tail : List Bool) (s : Store 10) (raw : s 0=TargetDebit.encoding xs++tail)
    (count : (s 1).length=xs.length) : skipAll.proc.result s 0=tail := by
  have safe : (1:Fin 10)∉skipField.writes := by decide
  induction xs generalizing s with
  | nil =>
    have h := (Proc.repeat_empty 1 _ (skipField.frame 1 safe) s (List.length_eq_zero_iff.mp count)).1
    change skipAll.proc.result s=s at h
    rw [h]; simpa [TargetDebit.encoding] using raw
  | cons n xs ih =>
    obtain ⟨b,bs,start⟩ := List.exists_cons_of_ne_nil (l:=s 1) (by intro h; simp [h] at count)
    let a := Function.update s (1:Fin 10) bs
    let t := skipField.proc.result a
    have call := (Proc.repeat_step 1 _ (skipField.frame 1 safe) s b bs start).1
    change skipAll.proc.result s=skipAll.proc.result t at call
    have h := (Allocation.atPort fieldSlots a (PackedNat.program.proc.result (a ∘ fieldSlots)) 0).trans (PackedNat.run (a ∘ fieldSlots)).1
    have inp : a 0=List.replicate n true++false::(TargetDebit.encoding xs++tail) := by
      simpa (disch := decide) [a,TargetDebit.encodeCons,D1.TapeCodec.natural,List.append_assoc,Function.update_of_ne] using raw
    change t 0=(PackedNat.split (a 0)).2 at h
    rw [inp,PackedNat.splitCode] at h
    have now : t 1=bs := (skipField.frame 1 safe a).trans (Function.update_self (1:Fin 10) bs s)
    rw [call]
    exact ih t h (by rw [now]; simpa [start] using count)

theorem run (xs : List ℕ) (tail : List Bool) (s : Store 10) (raw : s 0=TargetDebit.encoding xs++tail)
    (count : (s 1).length=xs.length) : program.proc.result s 0=tail ∧ program.proc.result s 2=TargetDebit.encoding xs := by
  let a := (assign (3:Fin 10) 0).proc.result s
  let b := skipAll.proc.result a
  let c := backwards.proc.result b
  let d := slice.proc.result c
  have input : a 0=TargetDebit.encoding xs++tail := ((assign (3:Fin 10) 0).frame 0 (by decide) s).trans raw
  have n : (a 1).length=xs.length := (congrArg List.length ((assign (3:Fin 10) 0).frame 1 (by decide) s)).trans count
  have cursor : b 0=tail := skipped xs tail a input n
  have bank : b 3=TargetDebit.encoding xs++tail := (skipAll.frame 3 (by decide) a).trans
    (by simpa only [a,assign,Proc.assign_result,Function.update_self] using raw)
  have c0 : c 0=tail := (backwards.frame 0 (by decide) b).trans cursor
  have backward : c 6=tail.reverse++(TargetDebit.encoding xs).reverse := by
    simp (disch := decide) [c,backwards,seq,clear,moveRev,transfer,Function.update_of_ne,bank,List.reverse_append]
  have d6 := (Allocation.atPort sliceSlots c (WordChunk.program.proc.result (c ∘ sliceSlots)) 0).trans (WordChunk.run (c ∘ sliceSlots)).2.1
  change d 6=(c 6).drop (c 0).length at d6
  rw [c0,backward,←List.length_reverse (as:=tail),List.drop_append_length] at d6
  have start : d 0=tail := (slice.frame 0 (by decide) c).trans c0
  change restore.proc.result d 0=tail ∧ restore.proc.result d 2=_
  exact ⟨(restore.frame 0 (by decide) d).trans start,by simp (disch := decide) [restore,seq,clear,moveRev,transfer,d6,Function.update_of_ne]⟩

end Ssc.WordCode.TargetPrefix


