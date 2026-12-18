-- Prove2me | Definitions.hex_7e.hex_4d.Def_DynApproxIdx_Main_StaticDescriptorControls
-- name    : DynApproxIdx_Main_StaticDescriptorControls
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:53:41.989934+00:00
-- url     : https://prove2.me/theorems/7e4d34af-b424-5d1d-843e-caa15c545999
-- title:
--   Control probes on static errata paths
-- statement:
--   At a nonempty positive-budget state compute the divergence, end tests, terminal letter, remaining pattern descriptors and corrected alternatives. Record both walks, the read and the segment splits.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_ef.hex_4e.Def_DynApproxIdx_Main_StaticDescriptorReach
set_option autoImplicit false
namespace DynApproxIdx.Main.DescLCE.FastLift
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.Fast

def refDesc (B : Build) (db : List Entry) : Desc := rowDesc (B [(0,ref db)]) 0

structure Decisions where
  off : ℕ
  patternEnd : Bool
  terminal : Bool
  letter : Option ℕ
  suffixWord : Desc
  peeledWord : Desc
  corrected : List Desc
  cost : Cost
  visits : ℕ

def decisions (src : ℕ → Word) (edit : Bool) (R P : Desc) : Decisions :=
  let w := walkC src R P
  let a := descAt src P w.val
  let x := splitStored w.val P
  let y := splitStored 1 x.right
  let z := splitCopies edit true src R P
  ⟨w.val,decide (w.val = Desc.total P),decide (w.val = Desc.total R),a.1,x.right,y.right,
    z.copies,Cost.add (Cost.add w.cost a.2) z.cost,x.visits + y.visits + z.visits⟩

def Matches (src : ℕ → Word) (edit : Bool) (s : State) (u : Decisions) : Prop :=
  let d := cut s.2 s.1
  u.off = d ∧ u.patternEnd = decide (d = s.1.length) ∧
  u.terminal = decide (d = (ref s.2).length) ∧ u.letter = (s.1.drop d).head? ∧
  Desc.word src u.suffixWord = s.1.drop d ∧ Desc.word src u.peeledWord = (s.1.drop d).drop 1 ∧
  u.corrected.map (Desc.word src) = pc edit (ref s.2) s.1

def nodeCost (src : ℕ → Word) (edit : Bool) (B : Build) (Q : Word → Desc) (s : State) :=
  decisions src edit (refDesc B s.2) (Q s.1)

end DynApproxIdx.Main.DescLCE.FastLift

namespace DynApproxIdx.Main.DescLCE.FastLift
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.PairedResources
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.Fast

def controlWalk (edit : Bool) (prev : State → List State) : ℕ → State → List State
  | 0, _ => []
  | f+1, s => if s.2 = [] then [] else
      s :: ((lower edit s.2 s.1).flatMap prev ++ controlWalk edit prev f (tie edit s.2 s.1).next)

def controls (edit : Bool) : ℕ → State → List State
  | 0, _ => []
  | k+1, s => controlWalk edit (controls edit k) (depth s.2.length) s

structure NodeOK (src : ℕ → Word) (edit : Bool) (K : ℕ) (xs : List State) (t : Trace) : Prop where
  count : xs.length ≤ t.work
  states : ∀ s ∈ xs, ReadyAt src edit K s ∧ s.2 ≠ []

variable {src : ℕ → Word} {edit : Bool} {K : ℕ} {xs ys : List State} {t u : Trace}

end DynApproxIdx.Main.DescLCE.FastLift

namespace DynApproxIdx.Main.DescLCE.FastLift
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.PairedResources
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.Fast

end DynApproxIdx.Main.DescLCE.FastLift


