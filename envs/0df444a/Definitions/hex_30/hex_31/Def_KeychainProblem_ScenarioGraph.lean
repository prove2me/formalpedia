-- Prove2me | Definitions.hex_30.hex_31.Def_KeychainProblem_ScenarioGraph
-- name    : KeychainProblem_ScenarioGraph
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T17:40:57.00504+00:00
-- url     : https://prove2.me/theorems/30314cee-0af7-54af-bb87-b4da8eb360d7
-- title:
--   The scenario-prefix laminar matching instance
-- statement:
--   The left vertices are keys, the right vertices are nonempty observable chain prefixes, and the types of a prefix are the scenarios consistent with it. For a key $k$ and a prefix $o$, the edge has weight
--   $$
--   w_{k,o}=\sum_s p_s r_{k,o,s}.
--   $$
--   Here $r_{k,o,s}$ counts the remaining occurrences of key $k$, including the current round, when $o$ occurs in scenario $s$, $k$ is correct, and the current chain contains it. In every other case the contribution is zero. Each selected edge gives a row of the returned Protocol 2 table.
-- source:
--   Deo-Campo Vuong et al., arXiv:2509.06187v2, Section 3.2, Steps 1–2, pp. 11–12 (edge rewards and proof of Lemma 1).

import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios
import Definitions.hex_da.hex_b9.Def_KeychainProblem_Laminar

namespace KeychainProblem
namespace ScenarioGraph

abbrev Prefix (n : ℕ) := List (Finset (Fin n))

/-- List the nonempty prefixes in increasing order of length. -/
def prefixes {n : ℕ} (cs : Prefix n) : List (Prefix n) :=
  (List.range cs.length).map (fun t => cs.take (t+1))

/-- The first occurrence of each information set in the sequence of scenario prefixes. -/
def observations (I : ScenInst) : List (Prefix I.n) :=
  (I.S.flatMap fun e => prefixes e.1.chains).eraseDups

/-- Contribution of an initial discovery at an information set to a single scenario. -/
def contribution {n : ℕ} (s : Scenario n) (k : Fin n) (o : Prefix n) : ℕ :=
  if k = s.key ∧ o ≠ [] ∧ o <+: s.chains ∧ k ∈ o.getLastD ∅
  then (s.chains.drop (o.length-1)).countP (fun C => decide (k ∈ C)) else 0

/-- Keys are left vertices, prefixes are right vertices, and scenarios are types. -/
def graph (I : ScenInst) : MWLMInst where
  a := I.n
  b := (observations I).length
  c := I.S.length
  E := fun _ _ => true
  w := fun k j => (I.S.map fun e => e.2 * (contribution e.1 k ((observations I).get j) : ℚ)).sum
  T := fun j => Finset.univ.filter fun t => (observations I).get j <+: (I.S.get t).1.chains

/-- The table of a graph edge set. Unmatched information sets have no entry. -/
def table (I : ScenInst) (M : Finset (Fin I.n × Fin (observations I).length)) :
    List (Prefix I.n × Option (Fin I.n)) :=
  ((List.finRange I.n).flatMap fun k =>
    ((List.finRange (observations I).length).filter fun j => (k,j) ∈ M).map
      fun j => ((observations I).get j,some k))

end ScenarioGraph
end KeychainProblem


