-- Prove2me | Definitions.hex_af.hex_95.Def_DynApproxIdx_Main_NativeIntervalSeedPosition
-- name    : DynApproxIdx_Main_NativeIntervalSeedPosition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T00:44:12.386127+00:00
-- url     : https://prove2.me/theorems/af95a49d-11ab-5b52-b76c-91b6bf9c5df3
-- title:
--   Native interval seed-probe query position witness
-- statement:
--   For the native binary-search seed probe on a ready array, the execution returns the abstract interval answer and also exposes the lower-bound index in register 60. Whenever the seed answer is positive, the returned index addresses an array key in the queried interval. The result retains the bounded execution and machine simulation guarantees of the seed-probe implementation.
-- source:
--   Dynamic Approximate Text Indexing, indexed seed interval reporting construction.

import Definitions.hex_33.hex_19.Def_DynApproxIdx_Main_NativeSeedProbe

namespace DynApproxIdx.Main.NativeIntervalSeedPosition
open DynBrooks RangeTree.RAM NativeSeedProbe

def Spec : Prop :=
  ∀ (σ base lo hi : ℕ) (keys : Array ℕ) (s : NatState),
    128 ≤ base → base+keys.size<cap σ → lo<cap σ → hi<cap σ →
    (∀ i (h:i<keys.size),keys[i]<cap σ) → Ready base lo hi keys s →
    let ans:=ReportingIntervals.seedProbe keys lo hi
    ∃ n v, BEval (cap σ) program s n v ∧ n ≤ 7+8*ans.2.length ∧
      ans.2.length≤Nat.clog 2 (keys.size+1) ∧
      v.mem 22=(if ans.1 then 1 else 0) ∧
      v.mem 60=(TerminalPrefixSearch.seek (Nat.clog 2 (keys.size+1)) 0 keys.size
        (fun j=>decide (lo≤keys[j]?.getD 0))).1 ∧
      (ans.1=true → ∃ x,keys[(TerminalPrefixSearch.seek (Nat.clog 2 (keys.size+1)) 0 keys.size
        (fun j=>decide (lo≤keys[j]?.getD 0))).1]?=some x ∧ lo≤x ∧ x≤hi) ∧
      v.input=s.input ∧ v.output=s.output ∧ (∀j,¬scratch j → v.mem j=s.mem j) ∧
      ∀ (w pc:ℕ) (st:Config w) (P:Program) (ω:ℕ→BitVec w),
        (8*(program.degree+1))*Nat.clog 2 (σ+3) ≤ w → st.pc=pc → At P pc (program.emit.code pc) →
        Matches s (view st) → ∃ j,j ≤ (program.emit.size+2)*n ∧ (DynBrooks.run P ω st j).pc=pc+program.emit.size ∧
          Matches v (view (DynBrooks.run P ω st j)) ∧ (∀i<j,¬IsCompleted P (DynBrooks.run P ω st i)) ∧
          ∀i ≤ j,(DynBrooks.run P ω st i).coinPos=st.coinPos ∧ usedCells (DynBrooks.run P ω st i) ≤ usedCells st+i
end DynApproxIdx.Main.NativeIntervalSeedPosition


