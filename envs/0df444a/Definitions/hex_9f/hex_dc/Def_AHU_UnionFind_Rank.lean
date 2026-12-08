-- Prove2me | Definitions.hex_9f.hex_dc.Def_AHU_UnionFind_Rank
-- name    : AHU_UnionFind_Rank
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:52.348783+00:00
-- url     : https://prove2.me/theorems/9fdc0b89-7f0d-55ff-bc53-3e897fd6b952
-- title:
--   Rank of a vertex with respect to σ: its height after executing the UNIONs of σ
-- statement:
--   Let $\sigma$ be a sequence of UNION and FIND instructions on $n$ elements. Delete the FIND instructions from $\sigma$, execute the resulting sequence $\sigma'$ of UNION instructions by Algorithm 4.3 from the initial state, and let $s'$ be the resulting forest. The **rank** of a vertex $v$ is its height in $s'$.
--
--   **Formalization Note** The $m$-th UNION of $\sigma'$ breaks a tie with the same bit $\mathrm{tie}(m)$ as the $m$-th UNION in the run of $\sigma$, so the two runs make the same choices. `IsRankForest tie σ s'` says that $s'$ is the forest of $\sigma'$; `rank s' v` is the height of $v$ in it.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §4.7, p. 134 (definition of rank)

import Mathlib
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43

namespace AHU.UnionFind

/-!
# Rank of a vertex with respect to σ

Aho, Hopcroft & Ullman (1974), §4.7, p. 134 (PDF 143), Definition: the rank of a vertex with
respect to σ is obtained by (1) deleting the FIND instructions from σ, (2) executing the resulting
sequence σ′ of UNION instructions, (3) taking the height of `v` in the resulting forest.

The UNIONs of σ′ are executed with the same tie-breaking as in the run of σ: the `m`-th UNION of
σ′ is the `m`-th UNION of σ and both use `tie m`.
-/

/-- σ′: the sequence σ with its FIND instructions deleted. -/
def unionsOnly {n : ℕ} (σ : List (Instr n)) : List (Instr n) := σ.filter Instr.isUnion

/-- `s'` is the forest that results from executing σ′ (σ without its FINDs) from the initial
state, the `m`-th UNION breaking a tie by `tie m`. -/
def IsRankForest {n : ℕ} (tie : ℕ → Bool) (σ : List (Instr n)) (s' : State n) : Prop :=
  ∃ cost : ℕ, Run tie 0 (init n) (unionsOnly σ) cost s'

/-- The rank of `v`: its height in the forest `s'` resulting from σ′. -/
noncomputable def rank {n : ℕ} (s' : State n) (v : Fin n) : ℕ := height s'.father v

end AHU.UnionFind


