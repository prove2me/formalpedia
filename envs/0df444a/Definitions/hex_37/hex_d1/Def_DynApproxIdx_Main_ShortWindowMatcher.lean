-- Prove2me | Definitions.hex_37.hex_d1.Def_DynApproxIdx_Main_ShortWindowMatcher
-- name    : DynApproxIdx_Main_ShortWindowMatcher
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:21:39.096008+00:00
-- url     : https://prove2.me/theorems/37d186da-4ffb-509e-991e-341f47fc4562
-- title:
--   Direct short-window searches on indexed word fragments
-- statement:
--   An offset-only bounded Hamming and edit prefix search using the actual named fragment LCE indexes, the ordered feasible starting positions in one clipped window, and the measured numbers of LCE accesses and comparison probes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 9, particularly the actual searches on the windows of length at most m+3k associated with two-sided rectangle records.

import Definitions.hex_13.hex_7f.Def_DynApproxIdx_Main_NamedFragmentLCE
import Definitions.hex_7c.hex_12.Def_DynApproxIdx_Main_WindowSearch

namespace DynApproxIdx.Main.ShortWindow

structure Measure where
  score : ℕ
  lookups : ℕ
  probes : ℕ
  deriving DecidableEq, Repr

def charge (a : Measure) (n : ℕ) : Measure := ⟨a.score,a.lookups+1,a.probes+n⟩
def combine (a b : Measure) : Measure := ⟨a.score+b.score,a.lookups+b.lookups,a.probes+b.probes⟩
def stop (accept : Bool) : Measure := ⟨if accept then 1 else 0,0,0⟩

/-- All characters are accessed through the common-prefix query on the two
named indexes. The original upper text bound is enforced at each recursive call. -/
def visit (edit : Bool) (read : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Measure
  | k,p,q,m,n =>
    let observed:=read p q
    let d:=min (min m n) observed.1
    let work:=if d=m then stop true else match k with
      | 0 => stop false
      | k+1 =>
        if d=n then
          if edit then visit edit read k (p+d+1) (q+d) (m-(d+1)) 0 else stop false
        else
          let sub:=visit edit read k (p+d+1) (q+d+1) (m-(d+1)) (n-(d+1))
          if edit then
            combine (visit edit read k (p+d+1) (q+d) (m-(d+1)) (n-d))
              (combine (visit edit read k (p+d) (q+d+1) (m-d) (n-(d+1))) sub)
          else sub
    charge work observed.2

def canEdit : QKind → Bool
  | .oneE | .allE => true
  | .oneH | .allH => false

/-- The window-specific feasible starts in increasing order. -/
def candidates (m k lo hi : ℕ) : List ℕ :=
  if lo+(m-k)≤hi then (List.range (hi-(lo+(m-k))+1)).map (lo+·) else []

def lce (A B : NamedFragmentLCE.NamedIndex) (m n p q : ℕ) : ℕ × ℕ :=
  let ans:=NamedFragmentLCE.search A B p q (min (m-p) (n-q))
  (ans.1,ans.2.length)

def trials (κ : QKind) (A B : NamedFragmentLCE.NamedIndex) (m n k lo hi : ℕ) :=
  let endPos:=min hi n
  (candidates m k lo endPos).map (fun a =>
    (a,visit (canEdit κ) (lce A B m n) k 0 a m (endPos-a)))

def positions (rows : List (ℕ × Measure)) :=
  (rows.filter (fun r => r.2.score>0)).map Prod.fst

end DynApproxIdx.Main.ShortWindow


