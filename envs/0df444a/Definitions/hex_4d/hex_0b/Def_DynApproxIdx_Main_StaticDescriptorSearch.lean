-- Prove2me | Definitions.hex_4d.hex_0b.Def_DynApproxIdx_Main_StaticDescriptorSearch
-- name    : DynApproxIdx_Main_StaticDescriptorSearch
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:34:00.846473+00:00
-- url     : https://prove2.me/theorems/4d0bceaf-1b4d-5ae4-b305-88a514e14e73
-- title:
--   Descriptor sorting and zero-budget interval search
-- statement:
--   Compare and classify descriptor rows via LCE, merge-sort the rows once, then perform two binary searches for the matching prefix block.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_37.hex_17.Def_DynApproxIdx_Main_StaticDescriptorWalk
import Definitions.hex_6e.hex_a5.Def_DynApproxIdx_Main_StaticIntervalLayout
set_option autoImplicit false
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b (lexLe)

abbrev CostLe (C : Cost) (pr it ou : ℕ) : Prop :=
  C.len = 0 ∧ C.lce + C.letter ≤ pr ∧ C.iter ≤ it ∧ C.outer ≤ ou

def isPreW : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => decide (a = b) && isPreW p s

def clsW (p s : Word) : ℕ := if isPreW p s then 1 else if lexLe s p then 0 else 2

def lexLetters : Option ℕ → Option ℕ → Bool
  | some x, some y => decide (x < y)
  | some _, none => false
  | none, _ => false

def lexTail (src : ℕ → List ℕ) (D E : Desc) (c : ℕ) : Bool × Cost :=
  if c = D.total then (true, Cost.zero)
  else (lexLetters (descAt src D c).1 (descAt src E c).1,
        Cost.add (descAt src D c).2 (descAt src E c).2)

def lexLeC (src : ℕ → List ℕ) (D E : Desc) : Bool × Cost :=
  ((lexTail src D E (walkC src D E).val).1,
   Cost.add (walkC src D E).cost (lexTail src D E (walkC src D E).val).2)

def lexLeD (src : ℕ → List ℕ) (D E : Desc) : Bool := (lexLeC src D E).1

def isPreC (src : ℕ → List ℕ) (p s : Desc) : Bool × Cost :=
  (decide ((walkC src p s).val = p.total), (walkC src p s).cost)

def isPreD (src : ℕ → List ℕ) (p s : Desc) : Bool := (isPreC src p s).1

def clsTail (src : ℕ → List ℕ) (p s : Desc) (c : ℕ) : ℕ × Cost :=
  if c = p.total then (1, Cost.zero)
  else if (lexTail src s p c).1 = true then (0, (lexTail src s p c).2)
  else (2, (lexTail src s p c).2)

def clsC (src : ℕ → List ℕ) (p s : Desc) : ℕ × Cost :=
  ((clsTail src p s (walkC src p s).val).1,
   Cost.add (walkC src p s).cost (clsTail src p s (walkC src p s).val).2)

def clsD (src : ℕ → List ℕ) (p s : Desc) : ℕ := (clsC src p s).1

def bsearchC (P : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if h : lo < hi then
    if P (lo + (hi - lo) / 2) then
      ((bsearchC P (lo + (hi - lo) / 2 + 1) hi).1, (bsearchC P (lo + (hi - lo) / 2 + 1) hi).2 + 1)
    else
      ((bsearchC P lo (lo + (hi - lo) / 2)).1, (bsearchC P lo (lo + (hi - lo) / 2)).2 + 1)
  else (lo, 0)
termination_by hi - lo
decreasing_by all_goals (first | omega | (simp_wf; omega))

def bsearchK (P : ℕ → Bool × Cost) (lo hi : ℕ) : ℕ × Cost :=
  if h : lo < hi then
    if (P (lo + (hi - lo) / 2)).1 then
      ((bsearchK P (lo + (hi - lo) / 2 + 1) hi).1,
        Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P (lo + (hi - lo) / 2 + 1) hi).2)
    else
      ((bsearchK P lo (lo + (hi - lo) / 2)).1,
        Cost.add (P (lo + (hi - lo) / 2)).2 (bsearchK P lo (lo + (hi - lo) / 2)).2)
  else (lo, Cost.zero)
termination_by hi - lo
decreasing_by all_goals (first | omega | (simp_wf; omega))

def rowDesc (T : List (ℕ × Desc)) (i : ℕ) : Desc := ((T[i]?).map Prod.snd).getD []

def rowsOf (src : ℕ → List ℕ) (T : List (ℕ × Desc)) : List (ℕ × List ℕ) :=
  T.map fun r => (r.1, r.2.word src)

def PCls (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) (le i : ℕ) : Bool × Cost :=
  (decide ((clsC src p (rowDesc T i)).1 ≤ le), (clsC src p (rowDesc T i)).2)

def zeroLoK (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) : ℕ × Cost :=
  bsearchK (PCls src p T 0) 0 T.length

def zeroHiK (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) : ℕ × Cost :=
  bsearchK (PCls src p T 1) 0 T.length

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets (Entry)
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b
  (lexLe isPre cls clsBlk fBlk sortRows zeroEmitD zeroLabD)

def sortRowsD (src : ℕ → List ℕ) (T0 : List (ℕ × Desc)) : List (ℕ × Desc) :=
  T0.mergeSort (fun a b => lexLeD src a.2 b.2)

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b

def searchCost (src : ℕ → List ℕ) (p : Desc) (T : List (ℕ × Desc)) : Cost :=
  Cost.add (zeroLoK src p T).2 (zeroHiK src p T).2

end DynApproxIdx.Main.DescLCE


