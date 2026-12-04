-- Prove2me | Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd
-- name    : VHC_IndependentMemberAdd
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-03T17:05:59.024158+00:00
-- url     : https://prove2.me/theorems/1e6f4e1d-d7c9-5c66-abc3-3001d8474f83
-- title:
--   Independent-set membership under vertex addition and a two-vertex reduction
-- statement:
--   Independent-Set-Member-Add asks whether adding at most k pool vertices places a preferred registered vertex in a maximum independent set. The reduction from Vertex-Cover-Member-Add uses two fresh registered vertices a,b linked by an edge, with a also linked to the old target. The addition pool and budget are preserved.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, arXiv:1811.05438, Theorems 9–10 and appendix pp. 20–21. Supporting construction for the Young voter-control hardness reductions.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC

abbrev MemberAddInput := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- Add at most k pool vertices so that the preferred registered vertex belongs
to some maximum independent set of the resulting induced graph. -/
def ISMemberAdd (x : MemberAddInput) : Prop :=
  let (V,U,E,k,p) := x
  Loopless E ∧ p ∈ V ∧ ∃ W : Finset ℕ, W ⊆ U.toFinset ∧ W.card ≤ k ∧
    InMaxIndependent (V.toFinset ∪ W) E p

namespace YoungControl

def gateVertex (V U : List ℕ) := (V ++ U).sum + 1

def gateEdges (S : Finset ℕ) (E : List (ℕ × ℕ)) (v a b : ℕ) :=
  (a,b) :: (a,v) :: E.filter (fun e => decide (e.1 ∈ S ∧ e.2 ∈ S))

/-- The fresh vertices are registered. The original vertex-addition pool and
budget carry over. Inputs failing the graph validity tests map to a fixed no-instance. -/
def gateInstance (x : MemberAddInput) : MemberAddInput :=
  let (V,U,E,k,v) := x
  if (∀ e ∈ E, e.1 ≠ e.2) ∧ v ∈ V then
    let a := gateVertex V U
    (a :: (a+1) :: V, U, gateEdges (V ++ U).toFinset E v a (a+1), k, a)
  else ([],[],[],0,0)

end YoungControl
end VHC


