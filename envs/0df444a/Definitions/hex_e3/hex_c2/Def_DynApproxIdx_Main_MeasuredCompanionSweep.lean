-- Prove2me | Definitions.hex_e3.hex_c2.Def_DynApproxIdx_Main_MeasuredCompanionSweep
-- name    : DynApproxIdx_Main_MeasuredCompanionSweep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:30:17.301904+00:00
-- url     : https://prove2.me/theorems/e3c268c1-f751-5fac-84e1-381eca73598a
-- title:
--   Demand and fill sweeps of the actual native splice allocation interval
-- statement:
--   Visit only the new source address interval in a bounded number of passes. Emit each required record-building callback once, when both children are available.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_fc.hex_67.Def_DynApproxIdx_Main_MeasuredSpliceCompanion

namespace DynApproxIdx.Main.MeasuredCompanionSweep
open SignatureArena (Bin)

def sweep {α : Type} (step : ℕ→α→α) (atIndex : ℕ) : ℕ→α→α
  | 0,s=>s
  | n+1,s=>sweep step (atIndex+1) n (step atIndex s)

def rounds {α : Type} (step : α→α) : ℕ→α→α
  | 0,s=>s
  | n+1,s=>step (rounds step n s)

def ask (lo p : ℕ) (known : Finset ℕ) := if lo ≤ p then insert p known else known
def grow (mem : ℕ→ℕ) (lo p : ℕ) (known : Finset ℕ) :=
  if p∈known ∧ mem p≠0 then ask lo (mem (p+6)) (ask lo (mem (p+5)) known) else known
def down (mem : ℕ→ℕ) (lo hi : ℕ) := sweep (grow mem lo) lo (hi-lo)

structure State where
  done : Finset ℕ
  callsRev : List ℕ

def unlocked (mem : ℕ→ℕ) (done : Finset ℕ) (p : ℕ) := mem p=0 ∨ mem (p+5)∈done ∧ mem (p+6)∈done

def fill (mem : ℕ→ℕ) (asked : Finset ℕ) (p : ℕ) (s : State) : State :=
  if p∈asked ∧ p∉s.done ∧ (mem p=0 ∨ mem (p+5)∈s.done ∧ mem (p+6)∈s.done) then
    ⟨insert p s.done,p::s.callsRev⟩ else s
def up (mem : ℕ→ℕ) (lo hi : ℕ) (asked : Finset ℕ) := sweep (fill mem asked) lo (hi-lo)

def depth : Bin→ℕ
  | .tip ..=>0
  | .fork _ a b=>1+max (depth a) (depth b)

def nodes (mem : ℕ→ℕ) (p : ℕ) : Bin→Finset ℕ
  | .tip ..=>{p}
  | .fork _ a b=>insert p (nodes mem (mem (p+5)) a ∪ nodes mem (mem (p+6)) b)

/-- Existing subtrees already have companion records. Fresh branches can
share older source nodes at arbitrary addresses. -/
def previous (mem : ℕ→ℕ) (lo : ℕ) (ready : Finset ℕ) (p : ℕ) (t : Bin) : Prop :=
  if p<lo then p∈ready else match t with
  | .tip ..=>True
  | .fork _ a b=>previous mem lo ready (mem (p+5)) a ∧ previous mem lo ready (mem (p+6)) b

def askedFor (mem : ℕ→ℕ) (ready asked : Finset ℕ) (p : ℕ) (t : Bin) : Prop :=
  p∈ready ∨ p∈asked ∧ match t with
  | .tip ..=>True
  | .fork _ a b=>askedFor mem ready asked (mem (p+5)) a ∧ askedFor mem ready asked (mem (p+6)) b

/-- Each physical source address is installed at most once, after the
companions of both children, including children reused from previous splices. -/
inductive Legal (mem : ℕ→ℕ) (lo hi : ℕ) (asked : Finset ℕ) : Finset ℕ→List ℕ→Finset ℕ→Prop
  | nil (s) : Legal mem lo hi asked s [] s
  | cons {s f p rest} (range : lo ≤ p ∧ p<hi) (planned : p∈asked) (fresh : p∉s) (allow : unlocked mem s p)
      (next : Legal mem lo hi asked (insert p s) rest f) : Legal mem lo hi asked s (p::rest) f

def demands (mem : ℕ→ℕ) (lo hi p h : ℕ) := rounds (down mem lo hi) h (ask lo p ∅)
def repair (mem : ℕ→ℕ) (lo hi p h : ℕ) (old : Finset ℕ) := rounds (up mem lo hi (demands mem lo hi p h)) (h+1) ⟨old,[]⟩

end DynApproxIdx.Main.MeasuredCompanionSweep


