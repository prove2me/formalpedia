-- Prove2me | Definitions.hex_53.hex_1d.Def_DynApproxIdx_Main_ReportingIntervals
-- name    : DynApproxIdx_Main_ReportingIntervals
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:25:20.909294+00:00
-- url     : https://prove2.me/theorems/531d907c-bc97-5568-8553-212d6c250d11
-- title:
--   Sparse reporting using global seeds and clipped edge anchors
-- statement:
--   Exact interval existence from a sorted global seed array and the clipped substring edge anchors, followed by sparse dyadic bisection. The routines use prepared numeric pattern split offsets and the actual indexed short-window matcher.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 7 and 9. An alternative to the extended-block reporting subroutine that exploits the bounded physical edge anchors of a clipped substring.

import Definitions.hex_bc.hex_80.Def_DynApproxIdx_Main_RectangleAnchorTrace
import Definitions.hex_e8.hex_90.Def_DynApproxIdx_Main_ClippedAnchorEdges
import Definitions.hex_37.hex_d1.Def_DynApproxIdx_Main_ShortWindowMatcher

namespace DynApproxIdx.Main.ReportingIntervals
open AnchorRect ClippedAnchor ShortWindow

def seedArray (a : AnchorTrace) := (a.seeds.sort (· ≤ ·)).toArray

/-- Binary search once in the sorted global seed array. No record list is
rescanned while the recursive reporting intervals are being handled. -/
def seedProbe (keys : Array ℕ) (lo hi : ℕ) : Bool × List ℕ :=
  let step:=fun j => decide (lo ≤ keys[j]?.getD 0)
  let ans:=TerminalPrefixSearch.seek (Nat.clog 2 (keys.size+1)) 0 keys.size step
  ((keys[ans.1]?).any (fun x => decide (lo ≤ x ∧ x ≤ hi)),ans.2)

noncomputable def splitWords (p : List ParseSymbol) (alpha : ℕ) :=
  (List.range (slots p alpha).length).map (splitAtSlot p alpha)

def nearby (cuts edges : List ℕ) (k lo hi : ℕ) : List ℕ :=
  let near:=edges.flatMap (fun center =>
    cuts.flatMap (fun cut =>
      (List.range (4*k+1)).map (fun d => lo+searchLo cut center k+d)))
  near++(List.range (2*k+1)).map (fun d => hi-2*k+d)

def options (cuts : List ℕ) (t : List ParseSymbol) (depth alpha reach k lo hi : ℕ) :=
  nearby cuts (centers t depth alpha reach) k lo hi

def direct (κ : QKind) (A B : NamedFragmentLCE.NamedIndex) (m n k a : ℕ) : Bool :=
  (positions (trials κ A B m n k a (a+m+k))).contains a

/-- Test the isolated candidates with a prepared list of physical edge coordinates. -/
def checkEdges (κ : QKind) (A B : NamedFragmentLCE.NamedIndex) (m n : ℕ) (keys : Array ℕ)
    (cuts edges : List ℕ) (k lo hi : ℕ) :=
  (seedProbe keys lo hi).1 || (nearby cuts edges k lo hi).any
    (fun a => decide (lo ≤ a ∧ a ≤ hi) && direct κ A B m n k a)

/-- The subtext is T[lo,min(|T|,hi+m-k)). Ordinary interior matches have
already reached the global seed array. Only edge rows and up to 2k rightmost
positions require direct work. -/
def check (κ : QKind) (A B : NamedFragmentLCE.NamedIndex) (m n : ℕ) (keys : Array ℕ)
    (cuts : List ℕ) (clipped : List ParseSymbol) (depth alpha reach k lo hi : ℕ) :=
  checkEdges κ A B m n keys cuts (centers clipped depth alpha reach) k lo hi

/-- Descend only into intervals whose test succeeds. The second component
counts every interval test, including negative child lookups. -/
def bisect (test : ℕ→ℕ→Bool) : ℕ → ℕ → ℕ → List ℕ × ℕ
  | f,lo,width =>
    if width=0 then ([],0) else
    if test lo (lo+(width-1)) then match f with
      | 0 => ([lo],1)
      | g+1 =>
        if width=1 then ([lo],1) else
        let left:=width/2
        let r:=bisect test g lo left
        let s:=bisect test g (lo+left) (width-left)
        (r.1++s.1,1+r.2+s.2)
    else ([],1)

end DynApproxIdx.Main.ReportingIntervals


