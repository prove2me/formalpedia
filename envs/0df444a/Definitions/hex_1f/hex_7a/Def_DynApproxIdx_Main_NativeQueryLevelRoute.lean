-- Prove2me | Definitions.hex_1f.hex_7a.Def_DynApproxIdx_Main_NativeQueryLevelRoute
-- name    : DynApproxIdx_Main_NativeQueryLevelRoute
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:27:57.153787+00:00
-- url     : https://prove2.me/theorems/1f7aec23-55cf-5a9d-bcce-73f181107fd3
-- title:
--   Dispatch the next physical query parse level
-- statement:
--   The RAM reads the actual level and depth limit, then branches to the next run pass, pair pass, or terminal handler.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_5c.Def_DynApproxIdx_Main_NativeBindQueryLayerLayout

namespace DynApproxIdx.Main.NativeQueryLevelRoute
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def fields := FixedScaleController.setAll [(7,.load (reg 63+24)),(8,.load (reg 63+25))]
def classify := Cmd.ifLt (reg 7) (reg 8) (.set 9 (1+reg 7%2)) (.set 9 0)
def prepare := Cmd.seq fields classify
def mark (j H : ℕ) := if j < H then 1+j%2 else 0
def route (pc pairs exit : ℕ) : Program :=
  [.sub 10 10 10,.sub 11 10 9,.bltz 11 (pc+4),.jmp exit,.one 11,.sub 11 11 9,.bltz 11 pairs]
def code (pc pairs exit : ℕ) : Program :=
  prepare.emit.code pc ++ route (pc+prepare.emit.size) pairs exit
def runsAt (pc : ℕ) := pc+prepare.emit.size+7
def allowance := (prepare.emit.size+2)*4+6
def regs : List ℕ := [7,8,9,10,11]

def Spec : Prop :=
  ∀ (σ w f j H pc pairs exit : ℕ) (P : Program) (η : ℕ → BitVec w) (c : Config w),
    128 ≤ f → f+26 < cap σ → j ≤ H → H < cap σ → 2 ≤ w →
    8*(prepare.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    (c.mem 63).toNat=f → (c.mem (f+24)).toNat=j → (c.mem (f+25)).toNat=H →
    c.pc=pc → At P pc (code pc pairs exit) →
    ∃ (cost : ℕ),cost ≤ allowance ∧ let d:=run P η c cost
      d.pc=(if j < H then if j%2=0 then runsAt pc else pairs else exit) ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀i,Outside 64 i → i∉regs → d.mem i=c.mem i) ∧ (∀i<cost,¬IsCompleted P (run P η c i)) ∧
      ∀i≤cost,(run P η c i).coinPos=c.coinPos ∧ usedCells (run P η c i)≤usedCells c+cost
end DynApproxIdx.Main.NativeQueryLevelRoute


