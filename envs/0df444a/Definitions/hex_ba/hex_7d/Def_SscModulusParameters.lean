-- Prove2me | Definitions.hex_ba.hex_7d.Def_SscModulusParameters
-- name    : SscModulusParameters
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:07:48.814729+00:00
-- url     : https://prove2.me/theorems/ba7d7816-00d1-586e-844f-df8fcb2a9658
-- title:
--   Degree and population of the modulus search
-- statement:
--   From the unary scale compute the extension degree, an adequate finite search budget and the selected coefficient word.

import Definitions.hex_52.hex_36.Def_SscModulusSelection
import Definitions.hex_e4.hex_b7.Def_SscModeWidth
import Definitions.hex_b6.hex_ff.Def_SscBoundedIndexRun
import Definitions.hex_45.hex_65.Def_SscPacketFields
import Definitions.hex_14.hex_d7.Def_SscSchedule

namespace Ssc.D1.ModulusParameters

open WordCode WordCode.WordProcedure WordCode.Resources

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def span (C n : ℕ) := 2*(C*n)*(n+1)

def seed : ℕ→WordProcedure.Command 4 5
  | 0 => clearAt 1
  | n+1 => (seed n).thenDo (pushAt 1 false)

theorem seeded (C : ℕ) (s : Store 4) : (seed C).eval s=Function.update s 1 (List.replicate C false) := by
  induction C with
  | zero => rfl
  | succ C ih =>
    simp only [seed,then_eval,pushAt_eval,ih,Function.update_self,List.replicate_succ]
    funext j; by_cases eq : j=1 <;> simp [eq,Function.update_of_ne]

def dimension (C : ℕ) : WordProcedure.Command 4 5 := sequence [
  seed C,call (binary BinaryWord.broadcast) 2 ![1,0],copyTo 3 0,pushAt 3 false,
  call (binary BinaryWord.broadcast) 2 ![2,3],appendTo 2 2]

def dimensionOp (C : ℕ) : Operation 9 1 :=
  operation (dimension C) (Fin.castAddEmb 3) 2 (fun s=>List.replicate (span C (s 0).length) false) (by
    intro s
    simp (disch := decide) [dimension,seeded,binary,BinaryWord.broadcast,Function.update_of_ne,PacketFields.copyZeros]
    have eq : ((s 0).length+1)*((s 0).length*C)+((s 0).length+1)*((s 0).length*C)=span C (s 0).length := by unfold span; ring
    exact eq)

def degreeOp : Operation 4 1 where
  input := Fin.castAddEmb 3
  output := 3
  body := ModeWidth.program
  eval s := List.replicate (Nat.clog 2 ((s 0).length+1)) false
  polynomial := ModeWidth.polynomial
  correct s := (ModeWidth.run s).2.2.2

def naturalOp : Operation 8 2 where
  input := Fin.castAddEmb 6
  output := 2
  body := BoundedIndex.program
  eval s := List.replicate (min (s 1).length (bitsValue (s 0))) true
  polynomial := BoundedIndex.polynomial
  correct := BoundedIndex.run

def settings (C : ℕ) : WordProcedure.Command 6 60 := sequence [
  call ((dimensionOp C).place (Fin.castAddEmb 51)) 1 ![0],
  call (degreeOp.place (Fin.castAddEmb 56)) 2 ![1],
  copyTo 3 1,pushAt 3 true,appendTo 3 3,
  copyTo 4 2,bitAt 5 true,appendTo 4 5,
  call (naturalOp.place (Fin.castAddEmb 52)) 3 ![4,3]]

theorem highest (e : ℕ) : bitsValue (List.replicate e false++[true])=2^e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [List.replicate_succ,List.cons_append]
    change 0+2*bitsValue (List.replicate e false++[true])=_
    rw [ih,pow_succ']; omega

theorem population (m : ℕ) : 2^Nat.clog 2 (m+1)≤(m+1)+(m+1) := by
  cases m with
  | zero => decide
  | succ n =>
    let e := Nat.clog 2 (n+1+1)
    have pos : 0<e := Nat.clog_pos (by decide) (by omega)
    have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) (by omega : 1<n+1+1)
    change 2^(e-1)<n+1+1 at h
    change 2^e≤_
    rw [show e=e-1+1 by omega,pow_succ]; omega

theorem parameters (C : ℕ) (s : Store 6) :
    let a := (settings C).eval s
    let e := extensionDegree C (s 0).length
    a 2=List.replicate e false ∧ a 3=List.replicate (2^e) true := by
  let n := (s 0).length
  let m := span C n
  let e := Nat.clog 2 (m+1)
  change (settings C).eval s 2=List.replicate e false ∧ (settings C).eval s 3=List.replicate (2^e) true
  have cap := population m
  simp (disch := decide) [settings,Operation.place,dimensionOp,operation,degreeOp,naturalOp,Function.comp_apply,Function.update_of_ne]
  have eq : min ((m+1)+(m+1)) (bitsValue (List.replicate e false++[true]))=2^e := by rw [highest,min_eq_right cap]
  refine ⟨rfl,?_⟩
  change min (m+(m+1)+1) (bitsValue (List.replicate e false++[true]))=2^e
  rw [show m+(m+1)+1=(m+1)+(m+1) by omega]; exact eq

private theorem selectorEval (s : Store 2) : ModulusSelection.selector.eval s=ModulusSelection.selectWord (s 0) (s 1) := rfl

attribute [local irreducible] ModulusSelection.selector settings

def choose (C : ℕ) : WordProcedure.Command 6 60 :=
  (settings C).thenDo (call ModulusSelection.selector 0 ![2,3])

theorem selected (C : ℕ) (s : Store 6) :
    let e := extensionDegree C (s 0).length
    (choose C).eval s 0=ModulusSelection.selectWord (List.replicate e false) (List.replicate (2^e) true) := by
  obtain ⟨degree,pop⟩ := parameters C s
  simp only [choose,then_eval,call_eval,Function.update_self,selectorEval]
  change ModulusSelection.selectWord ((settings C).eval s 2) ((settings C).eval s 3)=_
  rw [degree,pop]

end Ssc.D1.ModulusParameters


