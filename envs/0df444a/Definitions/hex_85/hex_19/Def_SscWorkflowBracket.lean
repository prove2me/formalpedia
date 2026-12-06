-- Prove2me | Definitions.hex_85.hex_19.Def_SscWorkflowBracket
-- name    : SscWorkflowBracket
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:34.423434+00:00
-- url     : https://prove2.me/theorems/8519e144-46dd-5168-83a9-8f09279842ac
-- title:
--   Resource bounds for sequential conversion
-- statement:
--   Polynomial input and output conversions preserve a native routine's separate time and space bounds.

import Definitions.hex_18.hex_2c.Def_SscWorkflowSequence
import Definitions.hex_77.hex_aa.Def_SscWordResourceBounds

namespace Ssc.StackCode.Workflow.Bracket

open WordCode WordCode.Resources OAI.Algorithms.SubexponentialSAT

/-- A polynomial input conversion and output conversion around a separately linked machine. -/
def routine {v} (before : Block v) (center : Routine (v+3)) (after_ : Block v) :=
  sequence (word before.proc) (sequence center (word after_.proc))

def powerOf (x : Bound) : ℕ→Bound | 0=>.const 1 | n+1=>.mul (powerOf x n) x

@[simp] theorem powerOfEval (x : Bound) (n B : ℕ) : (powerOf x n).eval B=(x.eval B)^n := by
  induction n with
  | zero => simp [powerOf,Bound.eval]
  | succ n ih => simp [powerOf,Bound.eval,ih,pow_succ]

def firstRoom (B a : ℕ) := B^a+B+2

def middleRoom (k H d e : ℕ) := (k+3)*(H+1)+H^d+H^e+2

def envelope (k a d e f B : ℕ) : ℕ :=
  let H := firstRoom B a
  let P := middleRoom k H d e
  (k+3)*(B+1)+B^a+P+H^d+H^e+(P+2)^f+16

theorem exponent (k a d e f : ℕ) : ∃ q : ℕ,∀ B,2≤B → envelope k a d e f B≤B^q := by
  let N := Bound.size
  let C := Bound.const
  let H := Bound.add (.add (powerOf N a) N) (C 2)
  let K := C (k+3)
  let P := Bound.add (.add (.add (.mul K (.add H (C 1))) (powerOf H d)) (powerOf H e)) (C 2)
  let all_ := Bound.add (.add (.add (.add (.add (.add (.mul K (.add N (C 1))) (powerOf N a)) P) (powerOf H d)) (powerOf H e))
    (powerOf (.add P (C 2)) f)) (C 16)
  obtain ⟨q,h⟩ := all_.power
  exact ⟨q,fun B enough=>by simpa only [all_,P,K,H,N,C,Bound.eval,powerOfEval,envelope,firstRoom,middleRoom] using h B enough⟩

theorem measure {v} (p : Block v) (h : Poly p) :
    ∃ a : ℕ,∀ B s,2≤B → Fits s B → p.proc.bound s≤B^a ∧ Fits (p.proc.result s) (B^a) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨a,lim⟩ := c.power
  refine ⟨a,?_⟩
  intro B s enough fit; obtain ⟨t,z⟩ := hc B s enough fit
  exact ⟨t.trans (lim B enough),fits_mono z (lim B enough)⟩

theorem run {k B a d e f W t} (before : Block k) (center : Routine (k+3)) (after_ : Block k)
    (s z : Store k) (enough : 2≤B) (fit : Fits s B)
    (pre : before.proc.bound s≤B^a)
    (post : ∀ u b,2≤b → Fits u b → after_.proc.bound u≤b^f)
    (time_ : t≤((firstRoom B a)^d+1+(firstRoom B a)^e+3)*2^W)
    (work : center.Returns (middleRoom k (firstRoom B a) d e) (ListRegisterProgram.wordStore (before.proc.result s)) t (ListRegisterProgram.wordStore z)) :
    ∃ u≤envelope k a d e f B*2^W,
      (routine before center after_).Returns (envelope k a d e f B) (ListRegisterProgram.wordStore s) u
        (ListRegisterProgram.wordStore (after_.proc.result z)) := by
  let H := firstRoom B a
  let P := middleRoom k H d e
  let X := envelope k a d e f B
  have cutoff : 2≤P+2 := by omega
  have zcap : (pack (ListRegisterProgram.wordStore z)).length≤P := endBound work
  have finishCost := post z (P+2) cutoff (fits_mono (fitsPacked zcap) (by omega))
  have roomS := packedSize s fit
  obtain ⟨u,hu,first⟩ := wordReturns before.proc s (B:=X) (by change _≤(k+3)*(B+1)+B^a+P+H^d+H^e+(P+2)^f+16; omega)
  obtain ⟨v,hv,last⟩ := wordReturns after_.proc z (B:=X) (by change _≤(k+3)*(B+1)+B^a+P+H^d+H^e+(P+2)^f+16; omega)
  have room : P≤X := by change P≤(k+3)*(B+1)+B^a+P+H^d+H^e+(P+2)^f+16; omega
  have tail := sequenceReturns center (word after_.proc) (widen _ work room) last
  rw [max_self] at tail
  have both := sequenceReturns (word before.proc) _ first tail
  rw [max_self] at both
  let overhead := B^a+(P+2)^f+6
  let weight := H^d+1+H^e+3
  have total : overhead+weight≤X := by
    change B^a+(P+2)^f+6+(H^d+1+H^e+3)≤(k+3)*(B+1)+B^a+P+H^d+H^e+(P+2)^f+16
    omega
  have short : u+1+(t+1+(v+1)+1)≤overhead+weight*2^W := by
    change t≤weight*2^W at time_; dsimp only [overhead]; omega
  have rest := Nat.mul_le_mul_left overhead (Nat.one_le_two_pow (n:=W))
  have finalTime : u+1+(t+1+(v+1)+1)≤X*2^W := calc
    _ ≤ overhead+weight*2^W := short
    _ ≤ overhead*2^W+weight*2^W := Nat.add_le_add_right (by simpa only [Nat.mul_one] using rest) _
    _ = (overhead+weight)*2^W := (Nat.add_mul ..).symm
    _ ≤ X*2^W := Nat.mul_le_mul_right _ total
  exact ⟨_,finalTime,both⟩

end Ssc.StackCode.Workflow.Bracket


