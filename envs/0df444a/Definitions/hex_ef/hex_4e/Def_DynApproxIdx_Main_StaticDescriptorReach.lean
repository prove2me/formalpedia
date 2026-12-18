-- Prove2me | Definitions.hex_ef.hex_4e.Def_DynApproxIdx_Main_StaticDescriptorReach
-- name    : DynApproxIdx_Main_StaticDescriptorReach
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:43:31.882811+00:00
-- url     : https://prove2.me/theorems/ef4e0a48-bfbe-56bd-9ff2-cd3a4745b149
-- title:
--   Reachable correction lineages and exact leaf reads
-- statement:
--   Track corpus prefixes and suffixes, row and pattern corrections, and the nonempty zero-budget calls of Fast.query. Count binary-search costs on shared descriptor encodings.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_dc.hex_63.Def_DynApproxIdx_Main_StaticFastLayout
import Definitions.hex_4d.hex_0b.Def_DynApproxIdx_Main_StaticDescriptorSearch
import Definitions.hex_9c.hex_34.Def_DynApproxIdx_Main_StaticDescriptorCorrections
import Definitions.hex_c5.hex_5e.Def_DynApproxIdx_Main_StaticDescriptorLayer
set_option autoImplicit false
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets (Entry)
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2

inductive Reach (src : ℕ → List ℕ) (edit : Bool) : Bool → ℕ → Word → Prop
  | base (patternSide : Bool) (h : ℕ) : Reach src edit patternSide 0 (src h)
  | partTake {side : Bool} {e : ℕ} {w : Word} (d : ℕ) (a : Reach src edit side e w) :
      Reach src edit side e (w.take d)
  | partDrop {side : Bool} {e : ℕ} {w : Word} (d : ℕ) (a : Reach src edit side e w) :
      Reach src edit side e (w.drop d)
  | correction {side : Bool} {er e : ℕ} {r w v : Word} (a : Reach src edit false er r)
      (b : Reach src edit side e w) (hv : v ∈ if side then pc edit r w else dc edit r w) :
      Reach src edit side (e + 1) v

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE.FastLift
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.GroupRouting
open DynApproxIdx.Main.WeightedGroups
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.Fast DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open DynApproxIdx.Main.StaticErrataOracleIndex.EqualDepth

def Rows (src : ℕ → Word) (edit : Bool) (er : ℕ) (db : List Entry) : Prop :=
  ∀ x ∈ db, ∃ j ≤ er, Reach src edit false j x.2

def ReadyAt (src : ℕ → Word) (edit : Bool) (spent : ℕ) (s : State) : Prop :=
  ∃ ep er, ep + er ≤ spent ∧ Reach src edit true ep s.1 ∧ Rows src edit er s.2

variable {src : ℕ → Word} {edit : Bool} {er ep spent : ℕ} {db : List Entry} {p : Word}

end DynApproxIdx.Main.DescLCE.FastLift

namespace DynApproxIdx.Main.DescLCE.FastLift
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.WeightedGroups
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.Fast DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter
open DynApproxIdx.Main.StaticErrataOracleIndex.EqualDepth

end DynApproxIdx.Main.DescLCE.FastLift

namespace DynApproxIdx.Main.DescLCE.FastLift
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.WeightedGroups
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.Fast DynApproxIdx.Main.StaticErrataOracleIndex.NextLetter

def readWalk (edit : Bool) (prev : State → List State) : ℕ → State → List State
  | 0, _ => []
  | f+1, s => if s.2 = [] then [] else
      (lower edit s.2 s.1).flatMap prev ++ readWalk edit prev f (tie edit s.2 s.1).next

def reads (edit : Bool) : ℕ → State → List State
  | 0, s => if s.2 = [] then [] else [s]
  | k+1, s => readWalk edit (reads edit k) (depth s.2.length) s

def atZero (s : State) : Batch := (zeroLabD s.2, zeroEmitD s.1 s.2)

structure ReadOK (src : ℕ → Word) (edit : Bool) (K D : ℕ) (xs : List State) (t : Trace) : Prop where
  count : xs.length ≤ t.work
  emitted : (xs.map atZero).Sublist t.out
  states : ∀ s ∈ xs, ReadyAt src edit K s ∧ depth s.2.length ≤ D

variable {src : ℕ → Word} {edit : Bool} {K D : ℕ} {xs ys : List State} {t u : Trace}

end DynApproxIdx.Main.DescLCE.FastLift

namespace DynApproxIdx.Main.DescLCE.FastLift
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.ErrataBuckets
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.StaticErrataOracleIndex.Fast

abbrev Build := List Entry → List (ℕ × Desc)
def Encoder (src : ℕ → Word) (edit : Bool) (B : Build) (Q : Word → Desc) : Prop :=
  (∀ (xs : List Entry) (er : ℕ), Rows src edit er xs →
    rowsOf src (B xs) = xs ∧ ∀ r ∈ B xs, Desc.Valid src r.2 ∧ r.2.length ≤ 2 * er + 1) ∧
  (∀ (p : Word) (ep : ℕ), Reach src edit true ep p →
    Desc.word src (Q p) = p ∧ Desc.Valid src (Q p) ∧ (Q p).length ≤ 2 * ep + 1)

def lookupBatch (src : ℕ → Word) (B : Build) (Q : Word → Desc) (s : State) : Batch :=
  let S := tableBuild src (B s.2)
  (S.map Prod.fst, tableEmit src (Q s.1) S)

def lookupCost (src : ℕ → Word) (B : Build) (Q : Word → Desc) (s : State) : Cost :=
  searchCost src (Q s.1) (tableBuild src (B s.2))

def probeBound (K D : ℕ) := 2 * (D * (2*K + 4))
def loopBound (K D : ℕ) := 2 * (D * (6*K + 5))

end DynApproxIdx.Main.DescLCE.FastLift


