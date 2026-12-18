-- Prove2me | Definitions.hex_9c.hex_34.Def_DynApproxIdx_Main_StaticDescriptorCorrections
-- name    : DynApproxIdx_Main_StaticDescriptorCorrections
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:34:00.448474+00:00
-- url     : https://prove2.me/theorems/9c342080-2992-51b6-8b4d-4db38c6f7aa2
-- title:
--   Descriptor corrections and edit paths
-- statement:
--   Correct rows and patterns by a bounded family of descriptor splices at the first divergence. A path records which side incurs one edit or neither at each step.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_37.hex_17.Def_DynApproxIdx_Main_StaticDescriptorWalk
import Definitions.hex_6e.hex_a5.Def_DynApproxIdx_Main_StaticIntervalLayout
set_option autoImplicit false
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

def corpusDesc (src : ℕ → List ℕ) (h : ℕ) : Desc := [Seg.span h 0 (plen src h)]

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

def hcorrected (r w : Word) : List Word :=
  let d := lcp r w
  match r.drop d, w.drop d with
  | x :: _, _ :: ws => [w.take d ++ x :: ws]
  | _, _ => []

def corrLetter (src : ℕ → List ℕ) (R : Desc) (d : ℕ) : ℕ := ((descAt src R d).1).getD 0

def copiesD (src : ℕ → List ℕ) (R W : Desc) : List Desc :=
  let d := lceD src R W
  let b := corrLetter src R d
  if d < Desc.total R then
    if d < Desc.total W then
      [Desc.insertAt src W d b, Desc.deleteAt src W d, Desc.substAt src W d b]
    else [Desc.take src d W ++ [Seg.lit b]]
  else []

def patternsD (src : ℕ → List ℕ) (R P : Desc) : List Desc :=
  let d := lceD src R P
  let b := corrLetter src R d
  if d < Desc.total R ∧ d < Desc.total P then
    [Desc.deleteAt src P d, Desc.insertAt src P d b, Desc.substAt src P d b]
  else []

def correctedD (src : ℕ → List ℕ) (R W : Desc) : List Desc :=
  let d := lceD src R W
  let b := corrLetter src R d
  if d < Desc.total R ∧ d < Desc.total W then [Desc.substAt src W d b] else []

def dcD (edit : Bool) (src : ℕ → List ℕ) (R W : Desc) : List Desc :=
  if edit then copiesD src R W else correctedD src R W

def pcD (edit : Bool) (src : ℕ → List ℕ) (R P : Desc) : List Desc :=
  if edit then patternsD src R P else correctedD src R P

def corrCost (src : ℕ → List ℕ) (R W : Desc) : Cost :=
  Cost.add (walkC src R W).cost (descAt src R (lceD src R W)).2

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

abbrev StepFn := Desc → Desc → List Desc

def StepOK (src : ℕ → List ℕ) (stp : StepFn) : Prop :=
  ∀ R W : Desc, Desc.Valid src R → Desc.Valid src W →
    (stp R W).length ≤ 3 ∧ ∀ X ∈ stp R W, Desc.Valid src X ∧ X.length ≤ W.length + 2

inductive Edited (src : ℕ → List ℕ) (stp : StepFn) : ℕ → Desc → Prop
  | base (h : ℕ) : Edited src stp 0 (corpusDesc src h)
  | step {j : ℕ} {R W X : Desc} :
      Edited src stp j W → Desc.Valid src R → X ∈ stp R W → Edited src stp (j + 1) X
  | mono {j : ℕ} {D : Desc} : Edited src stp j D → Edited src stp (j + 1) D

def levelStep (stp : StepFn) (R : Desc) (L : List Desc) : List Desc := L.flatMap (stp R)

inductive Kind
  | lower
  | upper
  | equal

def Kind.rowEdit : Kind → ℕ
  | .lower => 1
  | _ => 0

def Kind.patEdit : Kind → ℕ
  | .upper => 1
  | _ => 0

abbrev Path := List (Kind × Desc)

def editsBy (w : Kind → ℕ) (ps : Path) : ℕ := (ps.map (fun p => w p.1)).sum
def rowEdits (ps : Path) : ℕ := editsBy Kind.rowEdit ps
def patEdits (ps : Path) : ℕ := editsBy Kind.patEdit ps

def alongBy (w : Kind → ℕ) (stp : StepFn) : Path → List Desc → List Desc
  | [], L => L
  | (k, R) :: ps, L => alongBy w stp ps (if w k = 0 then L else levelStep stp R L)

def rowsAlong (stpR : StepFn) : Path → List Desc → List Desc := alongBy Kind.rowEdit stpR
def patsAlong (stpP : StepFn) : Path → List Desc → List Desc := alongBy Kind.patEdit stpP

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

def rowWords (src : ℕ → List ℕ) (rows : List (ℕ × Desc)) : List (ℕ × List ℕ) :=
  rows.map fun x => (x.1, Desc.word src x.2)

def expandD (edit : Bool) (src : ℕ → List ℕ) (R : Desc) (rows : List (ℕ × Desc)) :
    List (ℕ × Desc) :=
  rows.flatMap fun x => (dcD edit src R x.2).map fun t => (x.1, t)

end DynApproxIdx.Main.DescLCE


