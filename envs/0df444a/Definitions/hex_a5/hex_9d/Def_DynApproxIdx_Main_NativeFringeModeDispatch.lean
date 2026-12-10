-- Prove2me | Definitions.hex_a5.hex_9d.Def_DynApproxIdx_Main_NativeFringeModeDispatch
-- name    : DynApproxIdx_Main_NativeFringeModeDispatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:01:24.870516+00:00
-- url     : https://prove2.me/theorems/a59df1ac-9e8f-57be-908c-01d58de33726
-- title:
--   Dispatch the sampled layer by its physical one-or-two-job tag
-- statement:
--   The compiled dispatch reads the serialized job count, installs the address of the first job, and selects exactly the one-job or the two-job continuation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_33.hex_2c.Def_DynApproxIdx_Main_NativeSampledPairFrame

namespace DynApproxIdx.Main.NativeFringeModeDispatch
open DynBrooks RangeTree.RAM SignatureArena
open RangeTree.RAM.Expr (reg)

def load := Cmd.seq (.set 62 (reg 20+3)) (.set 55 (cell 20 0))
def test (both : ℕ) : Program := [.one 54,.sub 54 54 55,.bltz 54 both]
def code (pc both : ℕ) : Program := load.emit.code pc ++ test both
def nextAt (pc both n : ℕ) := if n=2 then both else pc+load.emit.size+3
def changed : Finset ℕ := {54,55,62}

def Spec := ∀ (σ w pc both out tag : ℕ) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  2 < w → 8*(load.degree+1)*Nat.clog 2 (σ+3) ≤ w → 128 ≤ out → out+19 < cap σ →
  (tag=1 ∨ tag=2) → (s.mem 20).toNat=out → (s.mem out).toNat=tag → At P pc (code pc both) → s.pc=pc →
  ∃ k,k ≤ 2*(load.emit.size+2)+3 ∧ let d:=run P ω s k
    d.pc=nextAt pc both tag ∧ (d.mem 62).toNat=out+3 ∧ d.input=s.input ∧ d.output=s.output ∧
    (∀j,Outside 64 j → j∉changed → d.mem j=s.mem j) ∧
    (∀j<k,¬IsCompleted P (run P ω s j)) ∧ ∀j≤k,(run P ω s j).coinPos=s.coinPos ∧ usedCells (run P ω s j) ≤ usedCells s+↑k
end DynApproxIdx.Main.NativeFringeModeDispatch


