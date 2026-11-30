-- Prove2me | Definitions.hex_dc.hex_2a.Def_OAI_Combinatorics_EuclideanRamsey_NormalCost__EuclideanRamseyQuadratic
-- name    : OAI_Combinatorics_EuclideanRamsey_NormalCost__EuclideanRamseyQuadratic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T07:55:58.619983+00:00
-- url     : https://prove2.me/theorems/dc2a3e79-2217-4a78-9920-3ded3af554cc
-- title:
--   Orbit relation, conjugation-invariant costs on a subgroup, and multiplicative orbit averages
-- statement:
--   Let $G$ and $H$ be groups, and let $H$ act on a set $X$, written $(h,x)\mapsto hx$.
--
--   1. **Same orbit.** Points $x,y\in X$ *lie in the same orbit* if $hx=y$ for some $h\in H$.
--   2. **Normal cost on a subgroup.** For a subgroup $L\le G$, a *normal cost* on $L$ is a function $\gamma:G\to\mathbb{R}$ such that $\gamma(g)\ge 0$ for all $g\in G$, $\gamma(1)=0$, and
--   $$\gamma(g^{-1})=\gamma(g),\qquad\gamma(kgk^{-1})=\gamma(g),\qquad\gamma(gh)\le\gamma(g)+\gamma(h)\qquad(g,h\in L,\ k\in G).$$
--   Thus on $L$ the function $\gamma$ is a length function that is invariant under conjugation by arbitrary elements of $G$.
--   3. **Enumeration of a finite set.** For a finite set $H$, a fixed list $(h_1,\dots,h_{|H|})$ containing every element of $H$ exactly once.
--   4. **Orbit average.** For finite $H$ and a function $w:X\to G$, the *orbit average* $\bar w:X\to G$ is the ordered product along this enumeration,
--   $$\bar w(x)=\prod_{t=1}^{|H|}w(h_tx)=w(h_1x)\,w(h_2x)\cdots w(h_{|H|}x)\qquad(x\in X).$$
--
--   In a nonabelian group the arithmetic mean over an orbit is replaced by this product. If $N$ is a normal subgroup of $G$ with $w(hx)\in N$ for all $h\in H$, and $y$ lies in the orbit of $x$, then the factors of $\bar w(x)$ and $\bar w(y)$ agree up to a permutation, so $\bar w(x)\,\bar w(y)^{-1}$ lies in the commutator subgroup $[N,N]$. Repeated averaging therefore pushes differences along orbits down the derived series, while a normal cost, being subadditive and conjugation invariant, controls the size of the products that arise.
--
--   **Formalization Note** `SameOrbit x y` is `∃ h : H, h • x = y` (the acting group is an implicit argument). `NormalCost L` is a structure with fields `cost`, `nonneg`, `one`, `inv`, `conj`, `mul`; only `inv`, `conj` and `mul` are restricted to elements of `L`, and normality of `L` is not part of the structure. `groupList H` is `Finset.univ.toList` for `[Fintype H]`, an unspecified but fixed order, and `orbitAverage w x` is the `List.prod` of the mapped list, so its value may depend on that order.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/EuclideanRamsey/NormalCost.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/EuclideanRamsey/NormalCost.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the EuclideanRamseyQuadratic mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_ec.hex_21.Def_EuclideanRamseyQuadratic
import Definitions.hex_20.hex_4c.Def_OAI_Combinatorics_EuclideanRamsey_Model__EuclideanRamseyQuadratic
import Definitions.hex_b0.hex_2e.Def_OAI_Combinatorics_EuclideanRamsey_TensorNecessity__EuclideanRamseyQuadratic
import Definitions.hex_58.hex_a2.Def_OAI_Combinatorics_EuclideanRamsey_TensorDescent__EuclideanRamseyQuadratic
import Definitions.hex_0e.hex_03.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingKernel__EuclideanRamseyQuadratic
import Definitions.hex_ae.hex_f7.Def_OAI_Combinatorics_EuclideanRamsey_Hessian__EuclideanRamseyQuadratic
import Definitions.hex_21.hex_b1.Def_OAI_Combinatorics_EuclideanRamsey_DifferentialSplitting__EuclideanRamseyQuadratic
import Definitions.hex_1f.hex_14.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingMatrix__EuclideanRamseyQuadratic
import Definitions.hex_25.hex_ed.Def_OAI_Combinatorics_EuclideanRamsey_LatticeMoments__EuclideanRamseyQuadratic
import Definitions.hex_a0.hex_ef.Def_OAI_Combinatorics_EuclideanRamsey_Discretization__EuclideanRamseyQuadratic
import Definitions.hex_09.hex_3c.Def_OAI_Combinatorics_EuclideanRamsey_AdicLifting__EuclideanRamseyQuadratic
import Definitions.hex_58.hex_24.Def_OAI_Combinatorics_EuclideanRamsey_TensorPresentation__EuclideanRamseyQuadratic
import Definitions.hex_93.hex_6d.Def_OAI_Combinatorics_EuclideanRamsey_SignedRows__EuclideanRamseyQuadratic
import Definitions.hex_03.hex_bf.Def_OAI_Combinatorics_EuclideanRamsey_FiniteEuclidean__EuclideanRamseyQuadratic
import Definitions.hex_40.hex_f1.Def_OAI_Combinatorics_EuclideanRamsey_PathFractions__EuclideanRamseyQuadratic
import Definitions.hex_63.hex_b6.Def_OAI_Combinatorics_EuclideanRamsey_DerivedFractions__EuclideanRamseyQuadratic
import Definitions.hex_bf.hex_e2.Def_OAI_Combinatorics_EuclideanRamsey_PathWords__EuclideanRamseyQuadratic
import Definitions.hex_21.hex_51.Def_OAI_Combinatorics_EuclideanRamsey_UltrafilterStrings__EuclideanRamseyQuadratic
import Definitions.hex_ef.hex_73.Def_OAI_Combinatorics_EuclideanRamsey_PathSynchronization__EuclideanRamseyQuadratic
import Definitions.hex_6d.hex_82.Def_OAI_Combinatorics_EuclideanRamsey_CornerGroup__EuclideanRamseyQuadratic
import Definitions.hex_88.hex_8d.Def_OAI_Combinatorics_EuclideanRamsey_ColoringCompactness__EuclideanRamseyQuadratic

namespace OAI

universe uGroup uAction uPoint uAlpha

noncomputable section

open scoped TensorProduct RealInnerProductSpace
open scoped BigOperators
open Real Filter Topology MeasureTheory Polynomial
open Matrix MeasureTheory
open MeasureTheory
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory Matrix
open scoped TensorProduct
open scoped BigOperators Pointwise Topology
open MeasureTheory Filter
open scoped BigOperators Pointwise
open scoped BigOperators Topology
open scoped TensorProduct BigOperators
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
open scoped BigOperators RealInnerProductSpace
open Filter
open Set

namespace EuclideanRamsey
open scoped BigOperators commutatorElement
variable {G : Type uGroup} {H : Type uAction} {X : Type uPoint} [Group G] [Group H] [MulAction H X]

def SameOrbit (x y : X) : Prop := ∃ h : H,h • x=y
structure NormalCost (L : Subgroup G) where
  cost : G → ℝ
  nonneg : ∀ g,0≤cost g
  one : cost 1=0
  inv : ∀ g∈L,cost g⁻¹=cost g
  conj : ∀ g∈L,∀ k,cost (k*g*k⁻¹)=cost g
  mul : ∀ g∈L,∀ h∈L,cost (g*h)≤cost g+cost h
namespace NormalCost
variable {L : Subgroup G} [L.Normal] (c : NormalCost L)
end NormalCost

noncomputable def groupList (H : Type uAction) [Fintype H] : List H := (Finset.univ : Finset H).toList
noncomputable def orbitAverage [Fintype H] (w : X → G) (x : X) : G :=
  ((groupList H).map (fun h => w (h•x))).prod

end EuclideanRamsey

end

end OAI


