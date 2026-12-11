-- Prove2me | Definitions.hex_6f.hex_87.Def_DynApproxIdx_Main_NativeFallbackGate
-- name    : DynApproxIdx_Main_NativeFallbackGate
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:48:01.296514+00:00
-- url     : https://prove2.me/theorems/6f871967-3fdb-5abe-af65-366a7ecae26d
-- title:
--   Select the fixed-scale residual query path using the stored rejection flag
-- statement:
--   A load and three native instructions choose the rejected-tape handler exactly when the physical flag is set. The query arguments and surrounding heap are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout

namespace DynApproxIdx.Main.NativeFallbackGate
open DynBrooks RangeTree.RAM

def loadFlag (addr : ℕ) := Cmd.set 7 (.load (.lit addr))
def branchCode (rejected : ℕ) : Program := [.sub 8 8 8,.sub 8 8 7,.bltz 8 rejected]
def code (addr entry rejected : ℕ) : Program := (loadFlag addr).emit.code entry++branchCode rejected
def accepted (addr entry : ℕ) := entry+(loadFlag addr).emit.size+3
def allowance (addr : ℕ) := (loadFlag addr).emit.size+5

def Spec : Prop :=
  ∀ (σ w addr entry rejected : ℕ) (flag : Bool) (R : Program) (η : ℕ→BitVec w) (c : Config w) (s : NatState),
    128 ≤ addr → addr<cap σ → 0<w → 8*((loadFlag addr).degree+1)*Nat.clog 2 (σ+3)≤w →
    c.pc=entry → At R entry (code addr entry rejected) → Matches s (view c) → s.mem addr=(if flag then 1 else 0) →
    ∃ (t : ℕ),t≤allowance addr ∧ let d:=run R η c t
      d.pc=(if flag then rejected else accepted addr entry) ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀j,Outside 64 j → j≠7 → j≠8 → d.mem j=c.mem j) ∧ (∀j<t,¬IsCompleted R (run R η c j)) ∧
      ∀j≤t,(run R η c j).coinPos=c.coinPos ∧ usedCells (run R η c j)≤usedCells c+(allowance addr : ℕ)
end DynApproxIdx.Main.NativeFallbackGate


