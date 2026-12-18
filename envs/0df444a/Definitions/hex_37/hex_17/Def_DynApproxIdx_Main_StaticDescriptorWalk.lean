-- Prove2me | Definitions.hex_37.hex_17.Def_DynApproxIdx_Main_StaticDescriptorWalk
-- name    : DynApproxIdx_Main_StaticDescriptorWalk
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:32:42.17186+00:00
-- url     : https://prove2.me/theorems/37170b6a-ae1e-5adb-b953-61114b88462e
-- title:
--   Descriptor LCE walk and positional access
-- statement:
--   Segment navigation over literals and contiguous corpus slices. Count corpus length, letter and LCE probes separately from inner and outer loop iterations.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_40.hex_7c.Def_DynApproxIdx_Main_StaticCorrectionDescriptors
set_option autoImplicit false
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataDivergence

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

def plen (src : ℕ → List ℕ) (h : ℕ) : ℕ := (src h).length
def pletter (src : ℕ → List ℕ) (h i : ℕ) : ℕ := ((src h)[i]?).getD 0

def plce (src : ℕ → List ℕ) (h i h' i' : ℕ) : ℕ := lcp ((src h).drop i) ((src h').drop i')

structure Cost where
  lce : ℕ      
  letter : ℕ   
  len : ℕ      
  iter : ℕ     
  outer : ℕ    

namespace Cost
def zero : Cost := ⟨0, 0, 0, 0, 0⟩
def add (a b : Cost) : Cost :=
  ⟨a.lce + b.lce, a.letter + b.letter, a.len + b.len, a.iter + b.iter, a.outer + b.outer⟩
def oneLce : Cost := ⟨1, 0, 0, 0, 0⟩
def oneLetter : Cost := ⟨0, 1, 0, 0, 0⟩
def oneLen : Cost := ⟨0, 0, 1, 0, 0⟩
def oneIter : Cost := ⟨0, 0, 0, 1, 0⟩
def oneOuter : Cost := ⟨0, 0, 0, 0, 1⟩

def probes (c : Cost) : ℕ := c.lce + c.letter + c.len

def loops (c : Cost) : ℕ := c.iter + c.outer
end Cost

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.ErrataCosts

def Seg.n : Seg → ℕ
  | .span _ _ l => l
  | .lit _ => 1

def Seg.Valid (src : ℕ → List ℕ) : Seg → Prop
  | .span h o l => o + l ≤ (src h).length
  | .lit _ => True

def Desc.Valid (src : ℕ → List ℕ) (D : Desc) : Prop := ∀ s ∈ D, s.Valid src

def Desc.total (D : Desc) : ℕ := (D.map Seg.n).sum

def Seg.resolve (src : ℕ → List ℕ) : Seg → Seg
  | .span h o l => .span h (min o (src h).length) (min l ((src h).length - o))
  | .lit a => .lit a

def Seg.resolveCost : Seg → DynApproxIdx.Main.DescLCE.Cost
  | .span _ _ _ => DynApproxIdx.Main.DescLCE.Cost.oneLen
  | .lit _ => DynApproxIdx.Main.DescLCE.Cost.zero

def Desc.resolve (src : ℕ → List ℕ) (D : Desc) : Desc := D.map (Seg.resolve src)

def Desc.resolveCost : Desc → DynApproxIdx.Main.DescLCE.Cost
  | [] => DynApproxIdx.Main.DescLCE.Cost.zero
  | s :: D => DynApproxIdx.Main.DescLCE.Cost.add s.resolveCost (Desc.resolveCost D)

end DynApproxIdx.Main.ErrataCosts

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

def segLce (src : ℕ → List ℕ) : Seg → Seg → ℕ → ℕ × Cost
  | .span h o _, .span h' o' _, m => (min m (plce src h o h' o'), Cost.oneLce)
  | .span h o _, .lit a, m => (if pletter src h o = a then min m 1 else 0, Cost.oneLetter)
  | .lit a, .span h' o' _, m => (if pletter src h' o' = a then min m 1 else 0, Cost.oneLetter)
  | .lit a, .lit b, m => (if a = b then min m 1 else 0, Cost.zero)

structure MR where
  ok : Bool        
  cnt : ℕ          
  rest : Desc      
  cost : Cost

def matchC (src : ℕ → List ℕ) : Seg → Desc → MR
  | s, [] => ⟨decide (s.n = 0), 0, [], Cost.oneIter⟩
  | s, t :: E =>
    if s.n = 0 then ⟨true, 0, t :: E, Cost.oneIter⟩
    else if t.n = 0 then
      let r := matchC src s E
      ⟨r.ok, r.cnt, r.rest, Cost.add Cost.oneIter r.cost⟩
    else
      let m := min s.n t.n
      let q := segLce src s t m
      if q.1 < m then ⟨false, q.1, t :: E, Cost.add Cost.oneIter q.2⟩
      else if s.n < t.n then ⟨true, m, Seg.rest m t :: E, Cost.add Cost.oneIter q.2⟩
      else if s.n = t.n then ⟨true, m, E, Cost.add Cost.oneIter q.2⟩
      else
        let r := matchC src (Seg.rest m s) E
        ⟨r.ok, m + r.cnt, r.rest, Cost.add (Cost.add Cost.oneIter q.2) r.cost⟩

structure WR where
  val : ℕ
  cost : Cost

def walkC (src : ℕ → List ℕ) : Desc → Desc → WR
  | [], _ => ⟨0, Cost.zero⟩
  | s :: D, E =>
    let r := matchC src s E
    if r.ok then
      let w := walkC src D r.rest
      ⟨r.cnt + w.val, Cost.add (Cost.add Cost.oneOuter r.cost) w.cost⟩
    else ⟨r.cnt, Cost.add Cost.oneOuter r.cost⟩

def lceD (src : ℕ → List ℕ) (D E : Desc) : ℕ := (walkC src D E).val

def lceG (src : ℕ → List ℕ) (D E : Desc) : WR :=
  let w := walkC src (Desc.resolve src D) (Desc.resolve src E)
  ⟨w.val, Cost.add (Cost.add (Desc.resolveCost D) (Desc.resolveCost E)) w.cost⟩

def descAt (src : ℕ → List ℕ) : Desc → ℕ → Option ℕ × Cost
  | [], _ => (none, Cost.zero)
  | s :: D, i =>
    if i < s.n then
      match s with
      | .span h o _ => (some (pletter src h (o + i)), Cost.add Cost.oneIter Cost.oneLetter)
      | .lit a => (some a, Cost.oneIter)
    else
      let r := descAt src D (i - s.n)
      (r.1, Cost.add Cost.oneIter r.2)

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

end DynApproxIdx.Main.DescLCE


