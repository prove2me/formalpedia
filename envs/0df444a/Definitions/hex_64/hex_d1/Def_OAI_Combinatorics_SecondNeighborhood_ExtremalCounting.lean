-- Prove2me | Definitions.hex_64.hex_d1.Def_OAI_Combinatorics_SecondNeighborhood_ExtremalCounting
-- name    : OAI_Combinatorics_SecondNeighborhood_ExtremalCounting
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T12:04:14.535493+00:00
-- url     : https://prove2.me/theorems/64d1366f-a09d-4f3c-bb1d-051da873381f
-- title:
--   The counting objective $|P|+|Q|+\#\text{uncovered}$
-- statement:
--   Let $r$ be a relation on a finite set $V$ and let $P,Q\subseteq V\times V$ be sets of pairs. $(P,Q)$ is compatible (conflict-free) if there are no $a\in P$, $b\in Q$ with $a_1\to b_1$ and $b_2\to a_2$. The left image of $P$ is $\{z:\exists p,\ (p,z_2)\in P,\ p\to z_1\}$, and the right image of $Q$ is $\{z:\exists s,\ (z_1,s)\in Q,\ s\to z_2\}$. Define
--   $$
--   u(P,Q)=\bigl|\,(V\times V)\setminus\bigl(\mathrm{left}(P)\cup\mathrm{right}(Q)\bigr)\bigr|,\qquad \Omega(P,Q)=|P|+|Q|+u(P,Q).
--   $$
--
--   $\Omega$ balances the sizes of the pair sets against how many pairs they leave uncovered. The final argument takes an admissible configuration maximizing $\Omega$ and, under strict subset growth, produces an admissible configuration with larger $\Omega$, a contradiction.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/SecondNeighborhood/ExtremalCounting.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/SecondNeighborhood/ExtremalCounting.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the SeymourSecondNeighborhood mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Tauto
import Definitions.hex_ba.hex_84.Def_SeymourSecondNeighborhood
import Definitions.hex_d0.hex_f5.Def_OAI_Combinatorics_SecondNeighborhood_Basic
import Definitions.hex_4d.hex_5f.Def_OAI_Combinatorics_SecondNeighborhood_ReductionCore
import Definitions.hex_ac.hex_cd.Def_OAI_Combinatorics_SecondNeighborhood_Reindex
import Definitions.hex_27.hex_6e.Def_OAI_Combinatorics_SecondNeighborhood_MinimalCounterexample
import Definitions.hex_71.hex_9b.Def_OAI_Combinatorics_SecondNeighborhood_Deletion
import Definitions.hex_22.hex_43.Def_OAI_Combinatorics_SecondNeighborhood_TransitiveBlowup
import Definitions.hex_1e.hex_f5.Def_OAI_Combinatorics_SecondNeighborhood_PruningDefinitions
import Definitions.hex_6b.hex_6b.Def_OAI_Combinatorics_SecondNeighborhood_Matching
import Definitions.hex_48.hex_d9.Def_OAI_Combinatorics_SecondNeighborhood_AugmentedGraph
import Definitions.hex_7c.hex_11.Def_OAI_Combinatorics_SecondNeighborhood_MatchingAugmented
import Definitions.hex_a7.hex_64.Def_OAI_Combinatorics_SecondNeighborhood_GenericRankMatching
import Definitions.hex_52.hex_22.Def_OAI_Combinatorics_SecondNeighborhood_GenericRank
import Definitions.hex_5f.hex_e8.Def_OAI_Combinatorics_SecondNeighborhood_MatrixMaps
import Definitions.hex_cd.hex_83.Def_OAI_Combinatorics_SecondNeighborhood_KernelRestriction
import Definitions.hex_e8.hex_79.Def_OAI_Combinatorics_SecondNeighborhood_MaxSupportKernel
import Definitions.hex_f2.hex_14.Def_OAI_Combinatorics_SecondNeighborhood_KernelConflict
import Definitions.hex_a3.hex_27.Def_OAI_Combinatorics_SecondNeighborhood_GenericRankCoefficients
import Definitions.hex_7a.hex_02.Def_OAI_Combinatorics_SecondNeighborhood_MatrixMapsPolynomial
import Definitions.hex_3c.hex_99.Def_OAI_Combinatorics_SecondNeighborhood_GenericRankGlobalMinors
import Definitions.hex_d4.hex_07.Def_OAI_Combinatorics_SecondNeighborhood_KernelBasisLifts
import Definitions.hex_2c.hex_c0.Def_OAI_Combinatorics_SecondNeighborhood_ExtremalImages
import Definitions.hex_17.hex_33.Def_OAI_Combinatorics_SecondNeighborhood_ExtremalCompatibility

namespace OAI

namespace SeymourSecondNeighborhood.Extremal

open Pruning

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

def uncoveredCount (r : V → V → Prop) (P Q : Finset (V × V)) : ℕ :=
  (Finset.univ \ (leftImage r P ∪ rightImage r Q)).card

def objective (r : V → V → Prop) (P Q : Finset (V × V)) : ℕ :=
  P.card + Q.card + uncoveredCount r P Q

end

end SeymourSecondNeighborhood.Extremal

end OAI


