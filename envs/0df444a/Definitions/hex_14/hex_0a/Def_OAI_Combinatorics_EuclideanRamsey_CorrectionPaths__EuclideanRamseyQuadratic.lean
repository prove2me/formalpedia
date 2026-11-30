-- Prove2me | Definitions.hex_14.hex_0a.Def_OAI_Combinatorics_EuclideanRamsey_CorrectionPaths__EuclideanRamseyQuadratic
-- name    : OAI_Combinatorics_EuclideanRamsey_CorrectionPaths__EuclideanRamseyQuadratic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T08:00:19.175089+00:00
-- url     : https://prove2.me/theorems/140a4d16-7a94-490f-abc0-520646a90466
-- title:
--   Maximal single-coordinate fraction cost as a normal cost, and coordinate permutations of $\mathbb{R}^\ell$
-- statement:
--   Let $G$ be a group and $\iota$ a finite index set. Tuples in $G^\iota$ are multiplied coordinatewise, and for $i\in\iota$ and $g\in G$ we write $e_i(g)\in G^\iota$ for the tuple with $g$ in coordinate $i$ and $1$ elsewhere. A *graded path system* $P$ is a relation "$u$ holds at grade $n$" between tuples $u\in G^\iota$ and natural numbers $n$ such that every constant tuple holds at grade $0$ and, if $u$ holds at grade $m$ and $v$ at grade $n$, then $uv$ holds at grade $m+n$. Let $M_P$ be the monoid of tuples holding at some grade, and for $i\in\iota$ let
--   $$N_i=\{\,g\in G:\ e_i(g)=uv^{-1}\text{ for some }u,v\in M_P\,\},$$
--   a normal subgroup of $G$. The *single cost* $\operatorname{cost}_i(g)\in\mathbb{N}$ is the least $c$ such that $e_i(g)=uv^{-1}$ with $u$ holding at grade $m$, $v$ holding at grade $n$ and $m+n\le c$ (and $0$ if there is no such representation).
--
--   1. **Maximal cost.** $c_{\max}(g)=\max_{i\in\iota}\operatorname{cost}_i(g)$ for $g\in G$ (equal to $0$ if $\iota$ is empty); in particular $\operatorname{cost}_i(g)\le c_{\max}(g)$ for every $i\in\iota$.
--   2. **Normal cost from the maximal cost.** Let $L\le G$ be a subgroup with $L\subseteq N_i$ for every $i\in\iota$. Then $g\mapsto c_{\max}(g)$, viewed as a real-valued function on $G$, is a normal cost on $L$: it is nonnegative, vanishes at $1$, and for all $g,h\in L$ and $k\in G$
--   $$c_{\max}(g^{-1})=c_{\max}(g),\qquad c_{\max}(kgk^{-1})=c_{\max}(g),\qquad c_{\max}(gh)\le c_{\max}(g)+c_{\max}(h).$$
--   3. **Coordinate permutations.** For $\ell\in\mathbb{N}$ and a permutation $\sigma$ of $\{0,1,\dots,\ell-1\}$, the map $\pi_\sigma:\mathbb{R}^\ell\to\mathbb{R}^\ell$ given by $(\pi_\sigma x)_j=x_{\sigma^{-1}(j)}$ is a linear isometry of Euclidean space onto itself, and $\pi_{\mathrm{id}}$ is the identity map.
--
--   In the construction of monochromatic congruent copies, $G$ is the free group whose generators are the points of an infinite-dimensional Euclidean space, $P$ is the system of unit words of an injective configuration (products of constant tuples and of letter tuples of congruent copies, graded by the number of copies), and $L$ is a term of the derived series of the augmentation kernel. The maximal cost then measures how many copies are needed to correct each coordinate of a tuple separately, and combined with orbit averaging it bounds the total grade of the correcting words; this yields one tuple of words carrying two weighted paths whose weights have a prescribed small ratio. Coordinate permutations describe the situation in which corresponding points of two families in $\mathbb{R}^\ell$ differ by a permutation of coordinates, which is how such pairs of paths are produced from an algebraic criterion.
--
--   **Formalization Note** `GradedPaths.maxCost` is `Finset.univ.sup` of `singleCost` (with `[Fintype ι] [DecidableEq ι]`), and `single_le_maxCost` is the inequality in item 1. `singleCost` is a natural-number `sInf`, which is $0$ for $g\notin N_i$, but the cost axioms are only asserted on `L`. `normalCost L hL` is the resulting `NormalCost L`, with `hL : ∀ i, L ≤ singleFractions P.monoid P.diagonal i`; the construction uses only these inclusions. `permute σ` is `LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ` on `EuclideanSpace ℝ (Fin ℓ)`, and `permute_apply`, `permute_one` are simp lemmas.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/EuclideanRamsey/CorrectionPaths.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/EuclideanRamsey/CorrectionPaths.lean by skeleton subtraction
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
import Definitions.hex_dc.hex_2a.Def_OAI_Combinatorics_EuclideanRamsey_NormalCost__EuclideanRamseyQuadratic
import Definitions.hex_b5.hex_88.Def_OAI_Combinatorics_EuclideanRamsey_OrbitAveraging__EuclideanRamseyQuadratic

namespace OAI

universe uGroup uIndex uAction uPoint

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
open scoped BigOperators
variable {G : Type uGroup} {ι : Type uIndex} [Group G] [Fintype ι] [DecidableEq ι]
namespace GradedPaths
variable (P : GradedPaths ι G) (L : Subgroup G) [L.Normal]
variable (hL : ∀ i,L ≤ singleFractions P.monoid P.diagonal i)

def maxCost (g : G) : ℕ := Finset.univ.sup (fun i => P.singleCost i g)
lemma single_le_maxCost (i : ι) (g : G) : P.singleCost i g ≤ P.maxCost g :=
  Finset.le_sup (f := fun j => P.singleCost j g) (Finset.mem_univ i)
noncomputable def normalCost : NormalCost L where
  cost g := P.maxCost g
  nonneg g := Nat.cast_nonneg _
  one := by simp [maxCost,P.singleCost_one]
  inv g hg := by
    congr 1
    apply Finset.sup_congr rfl
    intro i _
    exact P.singleCost_inv i (hL i hg)
  conj g hg k := by
    congr 1
    apply Finset.sup_congr rfl
    intro i _
    exact P.singleCost_conjugate i (hL i hg) k
  mul g hg h hh := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    apply Finset.sup_le
    intro i _
    exact (P.singleCost_mul i (hL i hg) (hL i hh)).trans
      (add_le_add (P.single_le_maxCost i g) (P.single_le_maxCost i h))

end GradedPaths
end EuclideanRamsey
namespace EuclideanRamsey
open scoped BigOperators
variable {ι : Type uIndex} {H : Type uAction} {X : Type uPoint} [Fintype ι] [DecidableEq ι]
variable [Group H] [MulAction H X] [Fintype H] [Fintype X]

end EuclideanRamsey
namespace EuclideanRamsey
open scoped BigOperators

noncomputable def permute {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) :
    EuclideanSpace ℝ (Fin ℓ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ℓ) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
@[simp] lemma permute_apply {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin ℓ)) (j : Fin ℓ) : permute σ x j=x (σ.symm j) := rfl
@[simp] lemma permute_one {ℓ : ℕ} (x : EuclideanSpace ℝ (Fin ℓ)) :
    permute 1 x=x := by ext j; rfl

end EuclideanRamsey

end

end OAI


