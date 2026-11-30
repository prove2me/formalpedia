-- Prove2me | Definitions.hex_eb.hex_5e.Def_OAI_Analysis_BackwardIntertwiners_HilbertClassification
-- name    : OAI_Analysis_BackwardIntertwiners_HilbertClassification
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T02:12:19.604514+00:00
-- url     : https://prove2.me/theorems/eb5eb280-f8e4-4c35-b3bf-f494634ebc40
-- title:
--   Existence of a nonzero quasinilpotent operator with transitive commutant
-- statement:
--   Let $H$ be a complex Hilbert space and let $B(H)$ be the algebra of bounded complex-linear operators on $H$. For $T\in B(H)$, the *commutant* of $T$ is $\{T\}'=\{A\in B(H):AT=TA\}$. The commutant is called *transitive* if it has no nontrivial closed invariant subspace: whenever $K\subseteq H$ is a closed complex-linear subspace with $AK\subseteq K$ for every $A\in\{T\}'$, then $K=\{0\}$ or $K=H$. Equivalently, $T$ has no closed hyperinvariant subspace other than $\{0\}$ and $H$.
--
--   The proposition $\mathrm{MainClaim}(H)$ asserts that there exists $T\in B(H)$ such that
--   $$T\neq0,\qquad\lim_{n\to\infty}\|T^n\|^{1/n}=0,\qquad\text{and}\qquad\{T\}'\ \text{is transitive}.$$
--   The middle condition says that $T$ is quasinilpotent, i.e. its spectral radius is $0$.
--
--   This is the core of the project's main statement, which in addition asserts that the commutant $\{T\}'$ is a proper subalgebra of $B(H)$ and is closed in the strong operator topology. The property is invariant under unitary equivalence: if $U:H\to K$ is a surjective linear isometry onto another Hilbert space $K$ and $T$ witnesses $\mathrm{MainClaim}(H)$, then $UTU^{-1}$ witnesses $\mathrm{MainClaim}(K)$. Since all infinite-dimensional separable complex Hilbert spaces are isometrically isomorphic, it suffices to verify the claim on one convenient model space.
--
--   **Formalization Note** `MainClaim` takes $H$ as an implicit argument with `InnerProductSpace ℂ H` and `CompleteSpace H`; no separability or infinite-dimensionality is assumed in the definition. The limit is taken along $n\in\mathbb{N}$ of the real power $\|T^n\|^{1/n}$ (at $n=0$ the exponent $1/0$ equals $0$ by Lean's convention, which does not affect the limit). Transitivity is `TransitiveCommutant T`, which quantifies over closed submodules $K$ and over all operators $A$ with `A * T = T * A`. The file also opens a section for separable $H$ that contains no further definitions.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/BackwardIntertwiners/HilbertClassification.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/BackwardIntertwiners/HilbertClassification.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the BackwardIntertwiners mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_6b.hex_2c.Def_BackwardIntertwiners
import Definitions.hex_11.hex_fb.Def_OAI_Analysis_BackwardIntertwiners_ConvexEnvelope
import Definitions.hex_38.hex_51.Def_OAI_Analysis_BackwardIntertwiners_ConvolutionBounds
import Definitions.hex_91.hex_73.Def_OAI_Analysis_BackwardIntertwiners_CoefficientSupport
import Definitions.hex_de.hex_c4.Def_OAI_Analysis_BackwardIntertwiners_WeightSeparation
import Definitions.hex_0b.hex_87.Def_OAI_Analysis_BackwardIntertwiners_FiberTails
import Definitions.hex_6e.hex_2c.Def_OAI_Analysis_BackwardIntertwiners_ExplicitWeights
import Definitions.hex_2c.hex_8e.Def_OAI_Analysis_BackwardIntertwiners_HaarBase
import Definitions.hex_ce.hex_79.Def_OAI_Analysis_BackwardIntertwiners_FiberMaps
import Definitions.hex_67.hex_59.Def_OAI_Analysis_BackwardIntertwiners_BackwardWeights
import Definitions.hex_cf.hex_50.Def_OAI_Analysis_BackwardIntertwiners_GlobalOperators
import Definitions.hex_dd.hex_7b.Def_OAI_Analysis_BackwardIntertwiners_ErgodicTransitivity
import Definitions.hex_af.hex_3d.Def_OAI_Analysis_BackwardIntertwiners_OrdinaryStructure
import Definitions.hex_e1.hex_fa.Def_OAI_Analysis_BackwardIntertwiners_DiagonalSymbols
import Definitions.hex_3a.hex_bd.Def_OAI_Analysis_BackwardIntertwiners_PolarDiagonals

namespace OAI

namespace Hyperinvariant233
open Filter
open scoped Topology
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def MainClaim : Prop :=
  ∃ T : H →L[ℂ] H, T ≠ 0 ∧
    Tendsto (fun n : ℕ => ‖T ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) ∧
    TransitiveCommutant T

end Hyperinvariant233

namespace Hyperinvariant233
open Submodule TopologicalSpace
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

end Hyperinvariant233

end OAI


