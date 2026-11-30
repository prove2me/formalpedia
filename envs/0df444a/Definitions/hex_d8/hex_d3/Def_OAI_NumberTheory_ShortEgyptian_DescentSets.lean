-- Prove2me | Definitions.hex_d8.hex_d3.Def_OAI_NumberTheory_ShortEgyptian_DescentSets
-- name    : OAI_NumberTheory_ShortEgyptian_DescentSets
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T23:01:55.032296+00:00
-- url     : https://prove2.me/theorems/d8d3deae-dceb-4d1d-82a8-ee29edf0b900
-- title:
--   Short unit-fraction representations and the bad numerators at each level
-- statement:
--   A *unit-fraction representation* of a rational number $x$ is a finite list $n_1,\dots,n_r$ of natural numbers, each at least $2$, with $\frac1{n_1}+\cdots+\frac1{n_r}=x$ in $\mathbb{Q}$; repetitions are allowed and the order is irrelevant. Its length is $r$.
--
--   1. **Short representations.** For $M,Q,u,k\in\mathbb{N}$, the statement $\mathrm{Short}(M,Q,u,k)$ means
--
--      $$\frac{u}{MQ}\ \text{has a unit-fraction representation of length at most }k .$$
--
--   2. **Bad numerators at level $j$.** Let $S\in\mathbb{R}$ and $M,C,K,j\in\mathbb{N}$. Write $\log$ for the natural logarithm, $\lfloor\cdot\rfloor_+$ and $\lceil\cdot\rceil_+$ for floor and ceiling truncated at $0$, $D_X=204206$, $m(S)=\lfloor S/\log S\rfloor_+$, $X_j(S)=\exp\big(D_XS-m(S)j/10000\big)$ for the levels, $J(S)=\lceil (D_XS-m(S))/(m(S)/10000)\rceil_+$ for the depth, and $L_j(S,C)$ for the level multiplier, equal to $C$ if $e^S<X_j(S)$ and to $1$ otherwise. Then
--
--      $$\mathcal B_j(S,M,C,K)=\Big\{u\in\mathbb{N}:\ 1\le u\le\lfloor X_j(S)\rfloor_+\ \text{ and not }\ \mathrm{Short}\big(M,\,L_j(S,C),\,u,\,K+\max\{J(S)-j,0\}\big)\Big\}.$$
--
--   Thus $\mathcal B_j$ consists of the numerators $u$ up to the $j$-th level for which $u/(ML_j)$ cannot be written with at most $K$ unit fractions plus one further unit fraction for each remaining level. In the descent, $K$ is the terminal length: the bad set at the last level $J(S)$ is empty because of the terminal stage, and one greedy step against a good divisor moves a numerator from level $j$ to level $j+1$ at the cost of one unit fraction. Bounding the proportion of bad numerators level by level then shows that most numerators up to $X_0(S)=e^{D_XS}$ have short representations.
--
--   **Formalization Note** $\mathrm{Short}$ is `HasUnitSum M Q u k`, defined through `IsUnitSum x ns` (all entries at least $2$ and `unitSum ns = x`); the fraction $u/(MQ)$ is computed in $\mathbb{Q}$, so it equals $0$ when $MQ=0$ by Lean's convention. The bad set is `levelBad S M C K j`, a `Finset` obtained by filtering `Finset.Icc 1 (Nat.floor (level S j))`, and `depth S - j` is truncated natural subtraction, written $\max\{J(S)-j,0\}$ above.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/DescentSets.lean

-- Generated from openai/math@1581d4c lean/OAI/NumberTheory/ShortEgyptian/DescentSets.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the ShortEgyptianFractions mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_3c.hex_31.Def_ShortEgyptianFractions
import Definitions.hex_b3.hex_24.Def_OAI_NumberTheory_ShortEgyptian_Basic
import Definitions.hex_b1.hex_00.Def_OAI_NumberTheory_ShortEgyptian_FirstDerivative
import Definitions.hex_7a.hex_6d.Def_OAI_NumberTheory_ShortEgyptian_ReciprocalDifferences
import Definitions.hex_c6.hex_de.Def_OAI_NumberTheory_ShortEgyptian_IntervalDifferencing
import Definitions.hex_1b.hex_36.Def_OAI_NumberTheory_ShortEgyptian_IteratedDifferencing
import Definitions.hex_e3.hex_5e.Def_OAI_NumberTheory_ShortEgyptian_ParameterBounds
import Definitions.hex_b6.hex_9c.Def_OAI_NumberTheory_ShortEgyptian_FourierDiscrepancy
import Definitions.hex_f4.hex_b3.Def_OAI_NumberTheory_ShortEgyptian_WindowSpectrum
import Definitions.hex_12.hex_12.Def_OAI_NumberTheory_ShortEgyptian_WindowDiscrepancy
import Definitions.hex_f8.hex_ae.Def_OAI_NumberTheory_ShortEgyptian_EmpiricalDiscrepancy
import Definitions.hex_ae.hex_7f.Def_OAI_NumberTheory_ShortEgyptian_DivisorWeights
import Definitions.hex_e4.hex_7d.Def_OAI_NumberTheory_ShortEgyptian_TruncatedDivisors
import Definitions.hex_3b.hex_df.Def_OAI_NumberTheory_ShortEgyptian_SmoothBounds
import Definitions.hex_92.hex_35.Def_OAI_NumberTheory_ShortEgyptian_DivisorMoments
import Definitions.hex_11.hex_2f.Def_OAI_NumberTheory_ShortEgyptian_PrimeLists
import Definitions.hex_79.hex_d3.Def_OAI_NumberTheory_ShortEgyptian_PrimeProducts
import Definitions.hex_f0.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_HammingDistance
import Definitions.hex_e4.hex_f7.Def_OAI_NumberTheory_ShortEgyptian_SamplePartitions
import Definitions.hex_9d.hex_a4.Def_OAI_NumberTheory_ShortEgyptian_ProductCorrelations
import Definitions.hex_9e.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_ListSelection
import Definitions.hex_cf.hex_95.Def_OAI_NumberTheory_ShortEgyptian_LevelSelection
import Definitions.hex_b6.hex_43.Def_OAI_NumberTheory_ShortEgyptian_ListConstruction
import Definitions.hex_09.hex_aa.Def_OAI_NumberTheory_ShortEgyptian_ScaleGeometry
import Definitions.hex_8a.hex_73.Def_OAI_NumberTheory_ShortEgyptian_ScaleBounds
import Definitions.hex_32.hex_90.Def_OAI_NumberTheory_ShortEgyptian_ResidueSystem
import Definitions.hex_26.hex_53.Def_OAI_NumberTheory_ShortEgyptian_TerminalScale

namespace OAI

namespace ShortEgyptian

attribute [local instance] scaleFinDecidableEq

open scoped BigOperators
open Finset Classical

def HasUnitSum (M Q u k : ℕ) : Prop :=
  ∃ ns, IsUnitSum ((u:ℚ)/(M*Q)) ns ∧ ns.length ≤ k

noncomputable def levelBad (S : ℝ) (M C K j : ℕ) : Finset ℕ :=
  (Icc 1 ⌊level S j⌋₊).filter fun u => ¬HasUnitSum M (levelMultiplier S C j) u (K+(depth S-j))

end ShortEgyptian

end OAI


