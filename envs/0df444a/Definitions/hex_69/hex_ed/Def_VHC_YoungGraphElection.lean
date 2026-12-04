-- Prove2me | Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
-- name    : VHC_YoungGraphElection
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-03T17:14:03.147912+00:00
-- url     : https://prove2.me/theorems/69ed661c-8997-58d2-9804-378a044bfaf8
-- title:
--   Graph-to-Young election with complete cyclically padded ballots
-- statement:
--   The construction represents each vertex by a voter and each edge by a candidate block, with singleton tests for isolated vertices. Two balance candidates force a tie between vertex and supporting voter counts. A neighbor-test candidate distinguishes the preferred vertex. Cyclically rotating each auxiliary block across the potential ballots bounds the Young scores of its members.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_1e.hex_6f.Def_VHC_IndependentMemberAdd

namespace VHC.YoungControl

/-- Tests 0 through n-1 are singleton tests, one per vertex. Each remaining
test checks that the two endpoints of an input edge are not both selected. -/
def graphTests (vertices : List ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  vertices.map (fun u => [u]) ++ edges.map (fun e => [e.1,e.2])

def adjacentTo (E : List (ℕ × ℕ)) (v u : ℕ) : Bool :=
  (E.contains (v,u)) || (E.contains (u,v))

/-- Logical candidates are p=0, q=1, balance candidates 2 and 3,
the neighbor-test candidate 4, and test candidates starting at 5. -/
def vertexBallot (tests : List (List ℕ)) (bad : Bool) (u : ℕ) : List ℕ :=
  let ids := List.range tests.length
  let hit := fun i => (tests.getD i []).contains u
  [2] ++ (ids.filter hit).map (5 + ·) ++ (if bad then [1,4,0] else [1,0,4]) ++
    (ids.filter (fun i => !(hit i))).map (5 + ·) ++ [3]

def supportBallot (m : ℕ) (special : Bool) : List ℕ :=
  let tests := (List.range m).map (5 + ·)
  if special then [3,4,0,1] ++ tests ++ [2] else [3,4] ++ tests ++ [0,1,2]

/-- For c≥2, replace c by a block of N candidates. A ballot with serial
s cyclically rotates every such block by s. The two scored candidates
remain singletons. -/
def cloneBlock (N serial c : ℕ) : List ℕ :=
  if c < 2 then [c]
  else ((List.range N).rotate serial).map (fun j => 2 + (c-2)*N+j)

def cloneBallots (N first : ℕ) (profile : List (List ℕ)) : List (List ℕ) :=
  profile.zipIdx.map (fun bv => bv.1.flatMap (cloneBlock N (first + bv.2)))

abbrev GraphAddElection := List ℕ × List (List ℕ) × List (List ℕ) × ℕ × ℕ
abbrev GraphDelInput := List ℕ × List (ℕ × ℕ) × ℕ × ℕ
abbrev GraphDelElection := List ℕ × List (List ℕ) × ℕ × ℕ

/-- One ballot per vertex, one special supporter, and enough ordinary supporters
to realize any independent set even after the entire deletion budget is spent.
The profile order gives every potential ballot a unique rotation. -/
def graphElection (V U : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) : GraphAddElection :=
  let tests := graphTests (V ++ U) E
  let ballot := fun u => vertexBallot tests (adjacentTo E v u) u
  let support := supportBallot tests.length true ::
      List.replicate (2 * (V.length + U.length + 1)) (supportBallot tests.length false)
  let registered := support ++ V.map ballot
  let N := registered.length + U.length
  let candidates := (List.range (5 + tests.length)).flatMap (cloneBlock N 0)
  (candidates, cloneBallots N 0 registered, cloneBallots N registered.length (U.map ballot), k, 0)

def graphAddElection (x : MemberAddInput) : GraphAddElection :=
  let (V,U,E,k,v) := x
  if (∀ e ∈ E, e.1 ≠ e.2) ∧ v ∈ V then
    let old := V.eraseDups
    let pool := U.eraseDups.filter (fun u => !(old.contains u))
    graphElection old pool E k v
  else ([],[],[],0,0)

def graphDelElection (x : GraphDelInput) : GraphDelElection :=
  let (V,E,k,v) := x
  if (∀ e ∈ E, e.1 ≠ e.2) ∧ v ∈ V then
    let old := V.eraseDups
    let (C,R,_,b,p) := graphElection old [] E (min k old.length) v
    (C,R,b,p)
  else ([],[],0,0)

end VHC.YoungControl


