-- Prove2me | Definitions.hex_d5.hex_15.Def_DynApproxIdx_Main_NativeWalkDyadicCover
-- name    : DynApproxIdx_Main_NativeWalkDyadicCover
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:42:28.710172+00:00
-- url     : https://prove2.me/theorems/d5153350-5cd1-5e23-89ec-ec2b2b42110a
-- title:
--   Visit the full mature dyadic cover in query order
-- statement:
--   A word-RAM loop visits all mature blocks in their coarsest-first order, with at most three calls per level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_4c.hex_52.Def_DynApproxIdx_Main_NativeWalkDyadicCoverRow

namespace DynApproxIdx.Main.NativeWalkDyadicCover
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open DelayedDyadic (levels)
open NativeDyadicLevelClock (mature coarse)

def lower : Cmd := Cmd.seq (.set 41 (reg 41/2)) (.set 42 (reg 42-1))
def program (inspect : Cmd) := Cmd.whileLt 0 (reg 41) (.seq (NativeWalkDyadicCoverRow.program inspect) lower)
def allowance (depth rate : ℕ) := depth*(8+3*(rate+2))+1

def visited (n l j : ℕ) : List DelayedDyadic.Block :=
  (List.range' (coarse n (2^l)) (j-coarse n (2^l))).map (fun i=>(l,i))

structure Workflow (R n rate : ℕ) (inspect : Cmd) (J : List DelayedDyadic.Block → NatState → Prop) : Prop where
  fits : 2 < R ∧ n+1 < R
  row : ∀ l prefixBlocks s,2^l < R → l < R → J prefixBlocks s →
    s.mem 40=n → s.mem 41=2^l → s.mem 42=l →
    NativeWalkDyadicCoverRow.Input R n l s inspect (fun _=>rate) (fun j=>J (prefixBlocks++visited n l j))
  lower : ∀p s, J p s → ∀x y,J p ((s.put 41 x).put 42 y)

def Spec : Prop :=
  (∀ (R n depth rate : ℕ) (inspect : Cmd) (J : List DelayedDyadic.Block → NatState → Prop) (s : NatState),
    Workflow R n rate inspect J → 2^depth < R → depth < R →
    s.mem 40=n → s.mem 41=2^depth → s.mem 42=depth → J [] s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ allowance (depth+1) rate ∧ BEval R (program inspect) s cost d ∧
      J (levels n 0 (depth+1)) d ∧ d.mem 40=n ∧ d.mem 41=0 ∧ d.mem 42=0) ∧
  ∀inspect,inspect.room → (program inspect).room
end DynApproxIdx.Main.NativeWalkDyadicCover


