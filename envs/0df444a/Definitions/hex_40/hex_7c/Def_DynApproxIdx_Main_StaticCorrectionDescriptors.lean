-- Prove2me | Definitions.hex_40.hex_7c.Def_DynApproxIdx_Main_StaticCorrectionDescriptors
-- name    : DynApproxIdx_Main_StaticCorrectionDescriptors
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T09:28:51.570949+00:00
-- url     : https://prove2.me/theorems/407c72e9-fdc5-5516-bd5d-7b99d2486398
-- title:
--   Corrected words as lists of corpus slices and literals
-- statement:
--   Segment operations for insertion, deletion and substitution in the static errata construction. Lengths count descriptor segments.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_bd.hex_e3.Def_DynApproxIdx_Main_StaticErrataLayer
set_option autoImplicit false
namespace DynApproxIdx.Main.ErrataCosts

inductive Seg
  | span (h off len : ℕ)
  | lit (a : ℕ)

abbrev Desc := List Seg

def Seg.word (src : ℕ → List ℕ) : Seg → List ℕ
  | .span h o l => ((src h).drop o).take l
  | .lit a => [a]

def Seg.len (src : ℕ → List ℕ) (s : Seg) : ℕ := (s.word src).length

def Desc.word (src : ℕ → List ℕ) (D : Desc) : List ℕ := D.flatMap (Seg.word src)

def Seg.cut : ℕ → Seg → Seg
  | d, .span h o _ => .span h o d
  | d, .lit a => if d = 0 then .span 0 0 0 else .lit a

def Seg.rest : ℕ → Seg → Seg
  | d, .span h o l => .span h (o+d) (l-d)
  | _, .lit a => .lit a

def Desc.take (src : ℕ → List ℕ) : ℕ → Desc → Desc
  | _, [] => []
  | d, s :: D =>
    if d = 0 then [] else
    if d < s.len src then [s.cut d] else s :: Desc.take src (d - s.len src) D

def Desc.drop (src : ℕ → List ℕ) : ℕ → Desc → Desc
  | _, [] => []
  | d, s :: D =>
    if d = 0 then s :: D else
    if d < s.len src then s.rest d :: D else Desc.drop src (d - s.len src) D

def Desc.insertAt (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) : Desc :=
  D.take src d ++ [.lit b] ++ D.drop src d

def Desc.deleteAt (src : ℕ → List ℕ) (D : Desc) (d : ℕ) : Desc :=
  D.take src d ++ D.drop src (d+1)

def Desc.substAt (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) : Desc :=
  D.take src d ++ [.lit b] ++ D.drop src (d+1)

end DynApproxIdx.Main.ErrataCosts


