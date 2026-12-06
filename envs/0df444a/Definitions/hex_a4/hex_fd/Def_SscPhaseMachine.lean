-- Prove2me | Definitions.hex_a4.hex_fd.Def_SscPhaseMachine
-- name    : SscPhaseMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:59.810623+00:00
-- url     : https://prove2.me/theorems/a4fda55a-b1f9-546a-bc32-4d974b7b9f4f
-- title:
--   Computing recursive phase sizes
-- statement:
--   A finite routine computes the exact two width parameters from the binary logarithm of the scale and the current depth by successive unary halvings.

import Definitions.hex_0b.hex_23.Def_SscWordLimit
import Definitions.hex_1a.hex_4e.Def_SscWordProcedureField
import Definitions.hex_10.hex_15.Def_SscWordProcedureInit
import Definitions.hex_e4.hex_b7.Def_SscModeWidth
import Definitions.hex_d8.hex_0b.Def_SscParameters

namespace Ssc.D1.PhaseMachine

open WordCode WordCode.WordProcedure WordCode.Resources

set_option maxRecDepth 4096

def half : Operation 4 1 where
  input := Fin.castAddEmb 3
  output := 0
  body := ModeWidth.half
  eval s := List.replicate ((s 0).length/2) true
  polynomial := ModeWidth.halfPoly
  correct s := (ModeWidth.halfRun s).1

def halve := half.place (Fin.castAddEmb 5)
def repeatHalf : ℕ→Command 5 9
  | 0 => idle
  | n+1 => (repeatHalf n).thenDo (call halve 2 ![2])

private theorem halved (s : Store 5) (n : ℕ) :
    ((repeatHalf n).eval s 2).length=(s 2).length/2^n ∧ ∀i:Fin 5,i≠2→(repeatHalf n).eval s i=s i := by
  induction n with
  | zero => simp [repeatHalf]
  | succ n ih =>
    constructor
    · simp [repeatHalf,halve,Operation.place,half,ih.1,pow_succ,Nat.div_div_eq_div_mul]
    · intro i ne; simp [repeatHalf,halve,ne,Function.update_of_ne,ih.2 i ne]

def start : Command 5 9 := sequence [copyTo 2 0,repeatHalf 17,copyTo 3 2]

theorem startValue (s : Store 5) :
    let a := start.eval s
    a 0=s 0 ∧ a 1=s 1 ∧ (a 2).length=phaseWidth (s 0).length 0 ∧ (a 3).length=phaseWidth (s 0).length 0 := by
  let t := Function.update s (2:Fin 5) (s 0)
  have h := halved t 17
  have phase : phaseWidth (s 0).length 0=(s 0).length/2^17 := by simp [phaseWidth,taperDenominator]
  simp only [start,seq_cons,seq_nil,copyTo_eval,phase]
  exact ⟨h.2 0 (by decide),h.2 1 (by decide),h.1,h.1⟩

def step : Command 5 9 := sequence [
  call WordLimit.takePrefix 2 ![2,0],call halve 2 ![2],appendTo 3 2]

theorem advanced (s : Store 5) :
    let word := List.replicate (min (s 0).length (s 2).length/2) true
    step.eval s= ![s 0,s 1,word,s 3++word,s 4] := by
  funext j; fin_cases j <;> simp (disch := decide) [step,WordLimit.takePrefix,operation,halve,half,Operation.place,Function.update_of_ne]

def loop : Command 5 9 := countedFields 1 0 (by decide) step (fun s=>congrFun (advanced s) 1)
  (fun s=>congrFun (advanced s) 0) 1 (by
    intro B s big fit j
    rw [advanced]; fin_cases j
    · exact (fit 0).trans (Nat.le_add_right ..)
    · exact (fit 1).trans (Nat.le_add_right ..)
    · simp; have := fit 0; omega
    · simp; have := fit 3; omega
    · exact (fit 4).trans (Nat.le_add_right ..))

def total (logSize depth : ℕ) := (Finset.range (depth+1)).sum (phaseWidth logSize)

theorem nextPhase (n j : ℕ) : phaseWidth n (j+1)=phaseWidth n j/2 := by
  simp [phaseWidth,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_assoc]
theorem nextTotal (n j : ℕ) : total n (j+1)=total n j+phaseWidth n (j+1) := Finset.sum_range_succ ..

private theorem visited (xs : List Bool) (s : Store 5) (n j : ℕ) (size : (s 0).length=n)
    (width : (s 2).length=phaseWidth n j) (acc : (s 3).length=total n j) :
    let out := iterate 1 step.eval xs s
    (out 2).length=phaseWidth n (j+xs.length) ∧ (out 3).length=total n (j+xs.length) := by
  induction xs generalizing j s with
  | nil => exact ⟨width,acc⟩
  | cons b bs ih =>
    let a := Function.update s (1:Fin 5) bs
    let t := step.eval a
    have h := advanced a
    have wle : phaseWidth n j≤n := Nat.div_le_self .. 
    have small : min (a 0).length (a 2).length=phaseWidth n j := by change min (s 0).length (s 2).length=_; rw [size,width,min_eq_right wle]
    have current : (t 2).length=phaseWidth n (j+1) := by
      have z := congrArg List.length (congrFun h 2)
      change (t 2).length=(List.replicate (min (a 0).length (a 2).length/2) true).length at z
      simpa only [small,List.length_replicate,nextPhase] using z
    have next : (t 3).length=total n (j+1) := by
      have z := congrArg List.length (congrFun h 3)
      change (t 3).length=(s 3++List.replicate (min (a 0).length (a 2).length/2) true).length at z
      simpa only [List.length_append,List.length_replicate,small,acc,nextTotal,nextPhase] using z
    have same : t 0=s 0 := congrFun h 0
    have end_ := ih t (j+1) ((congrArg List.length same).trans size) current next
    simpa only [iterate,List.length_cons,Nat.succ_add,Nat.add_succ] using end_

def program := sequence [start,loop,appendTo (w:=9) 3 3]

theorem computed (s : Store 5) :
    let out := program.eval s
    (out 2).length=phaseWidth (s 0).length (s 1).length ∧ (out 3).length=packetLogSize (s 0).length (s 1).length := by
  let a := start.eval s
  have h := startValue s
  have eq : total (s 0).length 0=phaseWidth (s 0).length 0 := by simp [total]
  have t := visited (a 1) a (s 0).length 0 (congrArg List.length h.1) h.2.2.1 (h.2.2.2.trans eq.symm)
  have len : (a 1).length=(s 1).length := congrArg List.length h.2.1
  simp only [Nat.zero_add,len] at t
  let z := loop.eval a
  change (z 2).length=_ ∧ (z 3++z 3).length=_
  exact ⟨t.1,by rw [List.length_append,show (z 3).length=_ from t.2,packetLogSize,two_mul]; rfl⟩

end Ssc.D1.PhaseMachine


