-- Prove2me | Definitions.hex_fe.hex_08.Def_SscContractTrace
-- name    : SscContractTrace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:19.401738+00:00
-- url     : https://prove2.me/theorems/fe08d916-714a-5be1-8f19-267049b6e826
-- title:
--   Execution of the two-stage interpreter
-- statement:
--   Compile an ordinary and leaf transition trace into a real run, with a bound on both transitions and space.

import Definitions.hex_5d.hex_e6.Def_SscRecursiveDriver
import Definitions.hex_77.hex_6f.Def_SscDriverTrace

namespace Ssc.D1.ContractTrace

open WordCode WordFunction StackCode StackCode.Workflow OAI.Algorithms.SubexponentialSAT

abbrev Word := List Bool

def route (raw : Word) := (ReturnStack.flag raw).head?

inductive Step (alu : BinaryMagnitude.Sound) (ctx : Word) (B : ℕ) (leaf : Word→Word→Prop) : Word→Word→Prop
  | ordinary {x} (small : x.length≤B) (enabled : ReturnStack.flag x=[false]) :
      Step alu ctx B leaf x (RecursiveDriver.control alu ![ctx,x])
  | external {x result} (small : x.length≤B) (enabled : ReturnStack.flag x=[true]) (correct : leaf x result) :
      Step alu ctx B leaf x (ReturnStack.completeLeaf x result)

theorem returned (x value : Word) : ReturnStack.flag (ReturnStack.completeLeaf x value)=[false] := by
  have mode := (ReturnStack.readState 2 value (ReturnStack.suffix x)).1
  simp only [ReturnStack.completeLeaf,ReturnStack.flag,mode]
  decide

set_option maxRecDepth 6000
attribute [local irreducible] RecursiveDriver.ordinary LeafBridge.work

noncomputable def bank (alu : BinaryMagnitude.Sound) (ctx x : Word) :=
  ListRegisterProgram.wordStore (SharedRegisters.bank (RecursiveDriver.width alu) ![ctx,x,ReturnStack.flag x])

theorem run {q} (M : Machine q) (alu : BinaryMagnitude.Sound) (leafDegree : ℕ) :
    ∃D,∀ (ctx : Word) (B W : ℕ) (leaf : Word→Word→Prop), 2≤B → ctx.length≤B →
    (∀ x value,leaf x value → ∃t≤B^leafDegree*2^W,(LeafBridge.machine M).Returns (B^leafDegree)
      (ListRegisterProgram.wordStore (LeafBridge.bank ctx x [true])) t
      (ListRegisterProgram.wordStore (LeafBridge.bank ctx (ReturnStack.completeLeaf x value) [false]))) →
    ∀x y n,DriverTrace.Trace (Step alu ctx B leaf) x y n → route x=some false → route y=none →
    ∃t≤n*(B^D*2^W+1),(RecursiveDriver.machine alu M).Returns (B^D) (bank alu ctx x) t (bank alu ctx y) := by
  obtain ⟨a,word⟩ := RecursiveDriver.ordinaryRun alu
  obtain ⟨b,embed⟩ := SharedRegisters.run RecursiveDriver.wideLeaf
    (le_max_right (RecursiveDriver.mainWidth alu) LeafBridge.Size) (LeafBridge.machine M) leafDegree
  let D := max a (max b leafDegree)
  refine ⟨D,?_⟩
  intro ctx B W leaf large room cost x y n tr init done_
  have one : 1≤B := by omega
  have bigA : B^a≤B^D := Nat.pow_le_pow_right one (le_max_left ..)
  have bigB : B^b≤B^D := Nat.pow_le_pow_right one ((le_max_left ..).trans (le_max_right ..))
  have bigLeaf : B^leafDegree≤B^D := Nat.pow_le_pow_right one ((le_max_right ..).trans (le_max_right ..))
  have jump (phase raw) : (TwoStage.select (RecursiveDriver.flag alu) phase).select (bank alu ctx raw)=route raw := by
    change (match bank alu ctx raw (RecursiveDriver.flag alu) with | []=>none | false::_=>some false | true::_=>some true)=_
    rw [show bank alu ctx raw (RecursiveDriver.flag alu)=ReturnStack.flag raw from RecursiveDriver.branch ..]
    unfold route
    cases ReturnStack.flag raw with
    | nil => rfl
    | cons h t => cases h <;> rfl
  apply DriverTrace.execute (bank alu ctx) (RecursiveDriver.flag alu) (RecursiveDriver.regular alu)
    (RecursiveDriver.leaf alu M) route (B^D) (B^D*2^W) jump _ tr done_ init
  intro raw next step
  cases step with
  | ordinary small live =>
    let next := RecursiveDriver.control alu ![ctx,raw]
    obtain ⟨t,time_,result⟩ := word B ctx raw (ReturnStack.flag raw) large room small (by rw [live]; simp; omega)
    have extra : B^D≤B^D*2^W := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact ⟨false,by simp [route,live],t,time_.trans (bigA.trans extra),widen _ result bigA⟩
  | @external val small live ok =>
    obtain ⟨t,time_,exec⟩ := cost raw val ok
    simp only [RecursiveDriver.nativeBank] at exec
    have elevated := embed B t _ _ large (RecursiveDriver.fit3 room small (by simp; omega)) exec
    have final_ := widen _ elevated bigB
    refine ⟨true,by simp [route,live],t,time_.trans (Nat.mul_le_mul_right _ bigLeaf),?_⟩
    change (RecursiveDriver.leaf alu M).Returns _ (bank alu ctx raw) _ (bank alu ctx (ReturnStack.completeLeaf raw val))
    simpa only [bank,live,returned,RecursiveDriver.leaf,RecursiveDriver.width] using final_

end Ssc.D1.ContractTrace


