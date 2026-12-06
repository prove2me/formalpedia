-- Prove2me | Definitions.hex_62.hex_a1.Def_SscPacketRowMachine
-- name    : SscPacketRowMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:53.685775+00:00
-- url     : https://prove2.me/theorems/62a17599-0425-529e-99a0-3189f43723b0
-- title:
--   A machine for a signed packet row
-- statement:
--   Finite code selects a port, reads the linear form and dense mode vector, and applies the required sign.

import Definitions.hex_f7.hex_65.Def_SscModePicker
import Definitions.hex_82.hex_64.Def_SscFormRun

namespace Ssc.D1.PacketRowMachine

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def choice {m} : Option (Fin m)→ℕ
  | none => 0
  | some i => i.val+1

def component {A m} (x : A×Vector A m) : Option (Fin m)→A
  | none => x.1
  | some i => x.2.get i

def selector : List WordOp := [⟨BinaryWord.unaryValue,5,0,0⟩,⟨BinaryWord.unaryRest,0,0,0⟩,⟨BinaryWord.atIndex,11,1,5⟩]

def prepare : List WordOp := [⟨BinaryWord.copy,13,9,9⟩,⟨BinaryWord.copy,15,10,10⟩,⟨BinaryWord.copy,12,4,4⟩]

def indices : Fin 8 ↪ Reg := ⟨![0,2,13,15,12,14,16,17],by decide⟩
def slots (v : ℕ) := indices.trans (publicPort v)

def pre {v} (K : Kernel v) := seq (words K selector) (FormMachine.program K)
def fetch {v} (K : Kernel v) := seq (words K prepare) (Allocation.place (slots v) ModePicker.program)

def fromBase {v} (K : Kernel v) (c : Reg) := call K (.ring .sub 12 c 12)
def normalize {v} (K : Kernel v) (positive : Bool) : Block (v+32) :=
  if positive then skip else branch (publicPort v 9) (fromBase K 8) (fromBase K 3) (fromBase K 3)
def sign {v} (K : Kernel v) := WordArithmetic.select (publicPort v 11) (normalize K)

def program {v} (K : Kernel v) := seq (pre K) (seq (fetch K) (sign K))

private theorem selectorStable {v} (K : Kernel v) : Stable (words K selector) := by
  apply WordPlan.wordStable
  intro x hx; simp [selector] at hx; rcases hx with rfl|rfl|rfl
  · exact BinaryWord.valueStable
  · exact BinaryWord.restStable
  · exact BinaryWord.indexStable

private theorem prepareStable {v} (K : Kernel v) : Stable (words K prepare) := by
  apply WordPlan.wordStable
  intro x hx; simp [prepare] at hx; rcases hx with rfl|rfl|rfl <;> exact assign_stable _ _

private theorem baseStable {v} (K : Kernel v) (b : Bool) : Stable (normalize K b) := by
  cases b
  · exact branch_growth _ (KernelIterations.ringStable K .sub 12 8 12)
       (KernelIterations.ringStable K .sub 12 3 12) (KernelIterations.ringStable K .sub 12 3 12)
  · exact stable_skip

theorem stable {v} (K : Kernel v) : Stable (program K) :=
  growth_seq (growth_seq (selectorStable K) (FormMachine.stable K))
    (growth_seq (growth_seq (prepareStable K) (Allocation.growth (slots v) ModePicker.stable))
      (WordArithmetic.selectGrowth _ _ (baseStable K)))

theorem polynomial {v} (K : Kernel v) : Poly (program K) := by
  have base (b : Bool) : Poly (normalize K b) := by
    cases b
    · exact branch_poly _ (callPoly K (.ring .sub 12 8 12)) (callPoly K (.ring .sub 12 3 12)) (callPoly K (.ring .sub 12 3 12))
    · exact poly_skip
  exact poly_seq (poly_seq (WordPlan.polynomial K _) (FormMachine.polynomial K))
    (poly_seq (poly_seq (WordPlan.polynomial K _) (Allocation.polynomial (slots v) ModePicker.polynomial))
      (WordArithmetic.selectPoly _ _ base))

theorem formFrame {v} (K : Kernel v) (s : Store (v+32)) (j : Reg) (h : j∉([0,4,5,6,7]:List Reg)) :
    (FormMachine.program K).proc.result s (publicPort v j)=s (publicPort v j) := by
  apply (FormMachine.program K).frame
  simp [FormMachine.program,FormMachine.loop,FormMachine.step,times,seq,WordArithmetic.select,branch,
    FormMachine.adding,skip,wordWrites,callWrites,dest,FormMachine.header,FormMachine.row] at *
  tauto

theorem selectorView (v : View) (i : ℕ) (rest : List Bool) (raw : v 0=TapeCodec.natural.write i++rest) :
    let t := simulate selector v
    t 0=rest ∧ t 11=[(v 1)[i]?.getD false] := by
  simp (disch := decide) [selector,simulate,WordOp.eval,BinaryWord.atIndex,raw,FormMachine.countWord,FormMachine.restWord,Function.update_of_ne]

theorem prepared (v : View) :
    let t := simulate prepare v
    t 13=v 9 ∧ t 15=v 10 ∧ t 12=v 4 := by
  simp (disch := decide) [prepare,simulate,WordOp.eval,BinaryWord.copy,Function.update_of_ne]

theorem chosen {A m} (codec : TapeCodec A) (xs : Vector A m) (c : A) (i : Option (Fin m)) :
    ModePicker.choose (xs.toList.map codec.write) (choice i) (codec.write c)=codec.write (component (c,xs) i) := by
  cases i with
  | none => exact ModePicker.chooseZero _ _
  | some i =>
    rw [choice,ModePicker.chooseIndex]
    have l : i.val<(xs.toList.map codec.write).length := by simpa using i.isLt
    simp [List.getElem?_eq_getElem l,component,Vector.get]

end Ssc.D1.PacketRowMachine


