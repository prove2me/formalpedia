-- Prove2me | Definitions.hex_bb.hex_51.Def_OAI_Analysis_MetricEntropy_CompressionDecoder
-- name    : OAI_Analysis_MetricEntropy_CompressionDecoder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T22:03:29.721038+00:00
-- url     : https://prove2.me/theorems/bb51e243-ced0-4275-a4cf-2d8ac6affc9a
-- title:
--   Decoding a compression code into an approximating function
-- statement:
--   These notions belong to a counterexample to the duality conjecture for metric entropy. For every $a,b\ge1$ there are $n$ and a symmetric convex body $K\subset\mathbb R^n$ with $\log N(K,Q_n)>b\log N(Q_n^\circ,a^{-1}K^\circ)$. Here $Q_n=[-1,1]^n$ is the cube, $K^\circ=\{y:\langle x,y\rangle\le1\text{ for all }x\in K\}$ is the polar (so $Q_n^\circ$ is the $\ell_1$ ball), and $N(A,B)$ is the least number of translates of $B$ covering $A$. A nonnegative column weighting $\mu$ with $\sum_y\mu_y\le1$ on columns $y=(v_y,T_y)$ gives the profile mixture $x\mapsto\sum_y\mu_y\varphi_h(d_{T_y}(x,v_y))$; compression approximates all such mixtures uniformly by a list whose size does not depend on the number of rows. Let $L_i$ be label maps with a fixed-label system $(\mathrm{enc},\mathrm{rep})$ with $q$ codes.
--
--   1. **Decoder.** A code with common index $i$, label codes $c_{j,k}$ and weight codes $w_{j,k,T}$ decodes to
--   $$
--   x\mapsto\sum_{j<h}\gamma_h(j)\sum_{k<s}\sum_{T\subseteq\{1..u\}}\delta\,w_{j,k,T}\ \mathbf 1\bigl[d_T(x,\mathrm{rep}_i(c_{j,k}))\le2j+1\bigr],
--   $$
--   with mesh $\delta=\theta/(s2^u)$. Only shared label data and the code enter, not the original centres or weights.
--   2. **Compression list.** The image of all codes under the decoder, a finite family of functions on $X$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/MetricEntropy/CompressionDecoder.lean

-- Generated from openai/math@1581d4c lean/OAI/Analysis/MetricEntropy/CompressionDecoder.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the MetricEntropyDuality mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Definitions.hex_bf.hex_6a.Def_MetricEntropyDuality
import Definitions.hex_c5.hex_81.Def_OAI_Analysis_MetricEntropy_FormDimension
import Definitions.hex_bc.hex_37.Def_OAI_Analysis_MetricEntropy_Parameters
import Definitions.hex_33.hex_1d.Def_OAI_Analysis_MetricEntropy_SymmetricIndex
import Definitions.hex_94.hex_40.Def_OAI_Analysis_MetricEntropy_SymmetricForms
import Definitions.hex_1f.hex_c1.Def_OAI_Analysis_MetricEntropy_Basic
import Definitions.hex_61.hex_8f.Def_OAI_Analysis_MetricEntropy_EntropyPair
import Definitions.hex_21.hex_c2.Def_OAI_Analysis_MetricEntropy_SupportPolar
import Definitions.hex_3f.hex_48.Def_OAI_Analysis_MetricEntropy_PolarCover
import Definitions.hex_49.hex_1b.Def_OAI_Analysis_MetricEntropy_CoordinateTransport
import Definitions.hex_ee.hex_ec.Def_OAI_Analysis_MetricEntropy_DirectionTuples
import Definitions.hex_7d.hex_88.Def_OAI_Analysis_MetricEntropy_FiniteProductCounting
import Definitions.hex_7b.hex_85.Def_OAI_Analysis_MetricEntropy_DirectionSampling
import Definitions.hex_ae.hex_65.Def_OAI_Analysis_MetricEntropy_SymmetricMultiplicity
import Definitions.hex_ed.hex_fb.Def_OAI_Analysis_MetricEntropy_FormPolynomials
import Definitions.hex_70.hex_0e.Def_OAI_Analysis_MetricEntropy_PolynomialZeroBound
import Definitions.hex_8a.hex_aa.Def_OAI_Analysis_MetricEntropy_FormContraction
import Definitions.hex_17.hex_9a.Def_OAI_Analysis_MetricEntropy_PartitionGraph
import Definitions.hex_a9.hex_bf.Def_OAI_Analysis_MetricEntropy_FieldGraphSeparation
import Definitions.hex_ba.hex_fa.Def_OAI_Analysis_MetricEntropy_LogProfile
import Definitions.hex_87.hex_01.Def_OAI_Analysis_MetricEntropy_GraphProfile
import Definitions.hex_e7.hex_9e.Def_OAI_Analysis_MetricEntropy_FiniteFieldRows
import Definitions.hex_69.hex_13.Def_OAI_Analysis_MetricEntropy_GreedyPivots
import Definitions.hex_5e.hex_83.Def_OAI_Analysis_MetricEntropy_CompressionLevels
import Definitions.hex_8c.hex_1e.Def_OAI_Analysis_MetricEntropy_ProfileMixtures
import Definitions.hex_9c.hex_68.Def_OAI_Analysis_MetricEntropy_LabelEncoding
import Definitions.hex_8d.hex_e9.Def_OAI_Analysis_MetricEntropy_CompressionCode
import Definitions.hex_cc.hex_5c.Def_OAI_Analysis_MetricEntropy_WeightRounding

namespace OAI

universe uX uLabel

/-!
# The fixed decoded family of compression approximants

The decoder uses only shared partition data, fixed label representatives, and
the finite code. Original column centers and coefficient vectors are absent
from its arguments. Every subset of the partition indices receives a weight
slot, so the enumeration includes every admissible-family encoding.
-/

noncomputable section

namespace MetricEntropyDuality

open scoped BigOperators

variable {X : Type uX} {u q : ℕ} {Label : Fin u → Type uLabel}

/-- Decode the common index, pivot labels, and rounded grouped weights into
an actual real-valued function on the original domain. -/
def compressionDecode (L : (i : Fin u) → X → Label i) (E : FixedLabels L q)
    (h s : ℕ) (θ : ℝ)
    (code : CompressionCode u q h s (weightCodeSize (roundingStep θ s u))) : X → ℝ :=
  fun x => ∑ j : Fin h, LogProfile.gamma h j.val *
    ∑ k : Fin s, ∑ T : Finset (Fin u),
      decodeWeight (roundingStep θ s u) (code.2.2 j k T) *
        CompressionLevels.ballIndicator L T (2 * j.val + 1) x
          (E.representative code.1 (code.2.1 j k))

/-- The actual finite family, fixed before choosing a coefficient vector. -/
def compressionList (L : (i : Fin u) → X → Label i) (E : FixedLabels L q)
    (h s : ℕ) (θ : ℝ) : Finset (X → ℝ) :=
  compressionImage (compressionDecode L E h s θ)

end MetricEntropyDuality

end

end OAI


