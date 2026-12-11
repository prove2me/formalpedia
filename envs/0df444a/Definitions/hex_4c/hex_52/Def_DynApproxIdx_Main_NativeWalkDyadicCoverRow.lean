-- Prove2me | Definitions.hex_4c.hex_52.Def_DynApproxIdx_Main_NativeWalkDyadicCoverRow
-- name    : DynApproxIdx_Main_NativeWalkDyadicCoverRow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:27:43.428231+00:00
-- url     : https://prove2.me/theorems/4c528ab7-23e2-5798-8865-dcbe10725f22
-- title:
--   Visit the mature blocks in one dyadic cover row
-- statement:
--   The RAM executes the visit callback on each actual mature block index in the row.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_cf.hex_00.Def_DynApproxIdx_Main_NativeDyadicLevelClock

namespace DynApproxIdx.Main.NativeWalkDyadicCoverRow
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeDyadicLevelClock (mature coarse)

def loop (inspect : Cmd) := Cmd.whileLt (reg 45) (reg 44) (.seq inspect (.set 45 (reg 45+1)))
def program (inspect : Cmd) := Cmd.seq NativeDyadicLevelClock.program (loop inspect)
def indices (n width : ℕ) := List.range' (coarse n width) (mature n width-coarse n width)
def work (n width : ℕ) (rate : ℕ→ℕ) := 5+((indices n width).map (fun i=>rate i+2)).sum

structure Input (R n l : ℕ) (s : NatState) (inspect : Cmd) (rate : ℕ → ℕ) (I : ℕ → NatState → Prop) : Prop where
  fits : 2 < R ∧ 2^l < R ∧ n+1 < R
  fields : s.mem 40=n ∧ s.mem 41=2^l ∧ s.mem 42=l
  prepare : ∀u,u.input=s.input → u.output=s.output →
    (∀j,j∉NativeDyadicLevelClock.regs → u.mem j=s.mem j) → I (coarse n (2^l)) u
  inspectReady : ∀ i u,coarse n (2^l) ≤ i → i < mature n (2^l) → I i u →
    u.mem 40=n → u.mem 41=2^l → u.mem 42=l → u.mem 44=mature n (2^l) → u.mem 45=i →
    ∃ (cost : ℕ) (d : NatState),cost ≤ rate i ∧ BEval R inspect u cost d ∧
      I (i+1) (d.put 45 (i+1)) ∧ d.mem 40=n ∧ d.mem 41=2^l ∧ d.mem 42=l ∧
      d.mem 44=mature n (2^l) ∧ d.mem 45=i

def Spec : Prop :=
  (∀ (R n l : ℕ) (s : NatState) (inspect : Cmd) (rate : ℕ → ℕ) (I : ℕ → NatState → Prop),
    Input R n l s inspect rate I →
    ∃ (cost : ℕ) (d : NatState),cost ≤ work n (2^l) rate ∧ BEval R (program inspect) s cost d ∧
      I (mature n (2^l)) d ∧ d.mem 40=n ∧ d.mem 41=2^l ∧ d.mem 42=l ∧ d.mem 45=mature n (2^l)) ∧
  ∀inspect,inspect.room → (program inspect).room
end DynApproxIdx.Main.NativeWalkDyadicCoverRow


