-- Prove2me | Definitions.hex_a9.hex_f6.Def_OAIQ844VE051
-- name    : OAIQ844VE051
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:58:22.170127+00:00
-- url     : https://prove2.me/theorems/a9f661fd-8442-593c-bed7-2dc1ef04e129
-- title:
--   Definitions bundle OAIQ844VE051 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 258 declarations of OpenAI's Lean: 83 definitions, 14 inductive types or structures, 2 instances and 159 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.area`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.bundleCodec`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sorted`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.totals`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.rank`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.Quick`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.output`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.testCost`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Legal`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.Good`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.Pinned`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.ext`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.ord`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.plans`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.Session.tally`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.padded`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Sim.row`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.allot`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.balance`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.cargo`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.hits`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.letterCodec`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.letters`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.partnerIndex`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.post`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.queueNet`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.raw`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.req`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.shift`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.sorter`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler.Net.A` and 57 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Shared_Batcher`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_DiskSpec`, `Transcendence_Tensor_Diagonal_Final`, `Transcendence_Tensor_Diagonal_GrammarStep`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostNetwork`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_Map`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_SeparatorBlock`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorSpec`, `Transcendence_Tensor_Diagonal_SeparatorTree`.
--
--   **Imports.** It imports the bundles `OAIQ844VE024`, `OAIQ844VE025` and `OAIQ844VE026` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE077`, `OAIQ844VE078`, `OAIQ844VE079` and `OAIQ844VE080`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.MinMax
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_92.hex_3b.Def_OAIQ844VE024
import Definitions.hex_63.hex_68.Def_OAIQ844VE025
import Definitions.hex_9a.hex_03.Def_OAIQ844VE026

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_Batcher
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

section Routing

/-- The low bit belongs to the offset, so every comparator is internal to its site. -/
theorem partner_local (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : j < h) :
    partner j (site * 2 ^ h + off) = site * 2 ^ h + partner j off := by
  have hstride : 2 ^ j < 2 ^ h := Nat.pow_lt_pow_right (by decide) hj
  rw [partner_split j site h ho]
  simp [Nat.div_eq_of_lt hstride, Nat.mod_eq_of_lt hstride, partner]

/-- A high bit changes the site and leaves every within-site offset unchanged. -/
theorem partner_cross (site : ℕ) {h j off : ℕ} (ho : off < 2 ^ h) (hj : h ≤ j) :
    partner j (site * 2 ^ h + off) = partner (j - h) site * 2 ^ h + off := by
  have hm : (2 ^ j : ℕ) % 2 ^ h = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hj)
  rw [partner_split j site h ho]
  simp [Nat.pow_div hj (by decide : 0 < (2 : ℕ)), hm, partner]

/-- The partner of a lower-half index lies at the same offset in the upper half. -/
theorem partner_lo {j i : ℕ} (hi : i < 2 ^ j) : partner j i = i + 2 ^ j := by
  simpa [partner, Nat.add_comm] using (partner_cross 0 hi (le_refl j))

/-- The reverse comparison sends the upper-half index back to its lower-half mate. -/
theorem partner_hi {j i : ℕ} (hi : i < 2 ^ j) : partner j (i + 2 ^ j) = i := by
  rw [← partner_lo hi, partner_partner]

end Routing

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

section Layers

variable {α : Type*}

variable [LinearOrder α]

theorem stride_left (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site) (comparatorLayer k direction x) =
      fun i ↦ lower up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, leftBase, comparatorLayer]
  rw [partner_local site hpos (Nat.lt_succ_self k), partner_lo i.isLt, hd i hpos]
  rw [ite_eq_left (by have := Nat.two_pow_pos k; omega)]

theorem stride_right (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α)
    (up : Bool) (hd : ∀ i < 2 ^ (k + 1), direction (site * 2 ^ (k + 1) + i) = up) :
    block k (2 * site + 1) (comparatorLayer k direction x) =
      fun i ↦ upper up (lo (block (k + 1) site x) i) (hi (block (k + 1) site x) i) := by
  funext i
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
  have hpos : i.val + 2 ^ k < 2 ^ (k + 1) := by rw [hpow]; omega
  simp only [block, lo, hi, rightBase, comparatorLayer]
  rw [show site * 2 ^ (k + 1) + 2 ^ k + i.val = site * 2 ^ (k + 1) + (i.val + 2 ^ k) by omega,
    partner_local site hpos (Nat.lt_succ_self k), partner_hi i.isLt, hd _ hpos,
    ite_eq_right (by omega)]

/-- A phase of addressed layers acts on every aligned block exactly as
`merge`, when that block has the indicated common direction. -/
theorem block_runStrides (k site : ℕ) (direction : ℕ → Bool) (x : ℕ → α) (up : Bool)
    (hd : ∀ i < 2 ^ k, direction (site * 2 ^ k + i) = up) :
    block k site (runStrides k direction x) = merge k up (block k site x) := by
  induction k generalizing site x with
  | zero => rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    apply eq_of_halves
    · simp only [runStrides, lo_block, merge, lo_join]
      rw [ih, stride_left k site direction x up hd]
      · simp only [lo_block]
      intro i hi
      rw [leftBase]
      apply hd
      omega
    · simp only [runStrides, hi_block, merge, hi_join]
      rw [ih, stride_right k site direction x up hd]
      · simp only [hi_block]
      intro i hi
      rw [rightBase, Nat.add_assoc]
      apply hd
      omega

/-- Every phase produces a recursively sorted block, ascending for even
block numbers and descending for odd ones. -/
theorem block_runPhases (a site : ℕ) (x : ℕ → α) :
    block a site (runPhases a x) = sort a (decide (site % 2 = 0)) (block a site x) := by
  induction a generalizing site with
  | zero => rfl
  | succ a ih =>
    rw [runPhases, block_runStrides _ _ _ _ _ (fun _ h ↦ phaseDirection_block _ _ h), sort]
    congr 1
    apply eq_of_halves <;> simp [ih]

end Layers

/-! ## Explicit-layer API -/

variable {α : Type*} [LinearOrder α]

theorem comparatorLayer_eq (j a : ℕ) (x : ℕ → α) (i : ℕ) :
    comparatorLayer j (phaseDirection a) x i =
      if i.testBit j = i.testBit a then min (x i) (x (partner j i))
      else max (x i) (x (partner j i)) := by
  unfold comparatorLayer
  simp only [phaseDirection_eq, lt_partner_iff, lower, upper]
  cases i.testBit j <;> cases i.testBit a <;> simp [min_comm, max_comm]

variable {b : ℕ}

theorem advance_firstBlock (l : Layer b) (x : ℕ → α) :
    advance (firstBlock b x) l =
      firstBlock b (comparatorLayer l.j (phaseDirection l.a) x) := by
  funext i
  simp [advance, firstBlock, Layer.minSel, comparatorLayer_eq, xorBit]

theorem strides_fold (a k : ℕ) (h : k ≤ b) (x : ℕ → α) :
    (strides b a k h).foldl advance (firstBlock b x) =
      firstBlock b (runStrides k (phaseDirection a) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [strides, List.foldl_cons, advance_firstBlock, ih]
    rfl

theorem length_phases (a : ℕ) (h : a ≤ b) :
    (phases b a h).length ≤ a ^ 2 := by
  induction a with
  | zero => simp [phases]
  | succ a ih =>
    rw [phases,List.length_append,length_strides]
    apply (Nat.add_le_add_right (ih (by omega)) _).trans
    rw [pow_two,pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

theorem phases_fold (a : ℕ) (h : a ≤ b) (x : ℕ → α) :
    (phases b a h).foldl advance (firstBlock b x) = firstBlock b (runPhases a x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [phases, List.foldl_append, ih, strides_fold]
    rfl

theorem length_layers (b : ℕ) : (layers b).length ≤ b ^ 2 := length_phases _ _

theorem layers_fold (x : Wires b α) :
    (layers b).foldl advance x = sort b true x := by
  let y (i : ℕ) := if h : i < 2 ^ b then x ⟨i,h⟩ else x 0
  have hx : x = firstBlock b y := by funext i; simp [firstBlock,y,i.isLt]
  rw [hx, layers, phases_fold]
  have hb (z : ℕ → α) : block b 0 z = firstBlock b z := by
    funext i; simp [block,firstBlock]
  simpa [hb] using block_runPhases b 0 y

@[simp] theorem logbook_last (x : Wires b α) :
    logbook x (Fin.last _) = sort b true x := by simp [logbook, layers_fold]

theorem logbook_succ (x : Wires b α) (i : Fin (layers b).length) :
    logbook x i.succ = advance (logbook x i.castSucc) ((layers b).get i) := by
  simp only [logbook, Fin.val_succ, Fin.val_castSucc,
    List.take_succ_eq_append_getElem i.isLt, List.foldl_append]
  rfl

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I V W α β : Type}

theorem Env.card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fin]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_Disk
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The disk condition on a connected map can be certified locally via the
usual face count; and we can preserve it when replacing a patch by another
disk (in some appropriate boundary order). When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type}

/-- Ability to lift boundary flows as if in a disk, to use when replacing a patch. -/
def OpenLift (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ l : List Plane, l.length = boundary.length → l.sum = 0 →
    ∃ u, G.Flow boundary u ∧ boundary.map u = l ∧ totalArea u = area l

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

variable {V : Type}

def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl

def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot

theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net

variable {b : ℕ} (n : Net V b)

def boundary : List (Dart V) := List.ofFn n.t

theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]

theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj

theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])

def A : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem flow_iff (x : n.A) : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨fun v => congrFun h v, x.property⟩⟩

def C : Submodule ℚ (Dart V → ℚ) where
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}
  add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

theorem cross (c : n.C) {d : Dart V} (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by
  simpa [face_apply] using c.property _ (n.other hd)

def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d

theorem flow_deriv (c : n.C) : n.g.Flow n.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c.val (v,p))
  · intro d hd
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd]

def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩

def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow (n.flow_deriv c), c.val (n.t 0))
  map_add' x y := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (x.val + y.val) d = deriv x.val d + deriv y.val d
    simp [deriv] <;> ring
  map_smul' r x := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (r • x.val) d = r • deriv x.val d
    simp [deriv, mul_sub]

theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩

theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)

def spike (d : Dart V) : n.A := ⟨single d - single (n.g.flip d), by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl⟩

theorem B_spike (d : Dart V) :
    n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext v
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
theorem endSpike_t (i j : Fin b) : (n.endSpike i).val (n.t j) = single i j := by
  simp [endSpike, single, n.inj.eq_iff]

theorem spike_t (d : Dart V) (j : Fin b) : (n.spike d).val (n.t j) = 0 := by
  have h : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
  simp [spike, single, h]; split_ifs <;> simp

theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩

theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]

section Area

variable [Fintype V]

theorem totalFormula (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this

def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]

theorem discrepancy_endSpike (a : Dart V → ℚ) (w : Fin b → ℚ) (i : Fin b) :
    n.discrepancy a w (n.endSpike i) = a (n.t i) - w i := by
  simp only [discrepancy, LinearMap.coe_mk, AddHom.coe_mk, endSpike_t, dot_single]
  simp [endSpike, dot_single]

theorem discrepancy_spike (a : Dart V → ℚ) (w : Fin b → ℚ) (d : Dart V) :
    n.discrepancy a w (n.spike d) = a d - a (n.g.flip d) := by
  simp [discrepancy, spike_t]
  simp [spike, mul_sub, Finset.sum_sub_distrib, dot_single]

variable [NeZero b]

theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) :
      n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    rw [← n.discrepancy_endSpike]; apply k
    rw [B_endSpike, hu]
  · intro d
    rw [← n.discrepancy_spike, ← map_sub]; apply k
    rw [B_spike, map_sub, hu, hu]

def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))

end Area

theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp
        (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      split_ifs <;> simp_all
    · funext d
      exact dite_eq_left d.property

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

namespace Net

variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)

include mark

theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [(mark (n.t i) i).mpr rfl]
  · intro h
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    rw [(mark _ i).mp hi]
    exact n.mem i

include perm

theorem mem_C (c : Dart V → ℚ) :
    c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  · intro hc
    apply r.invariant
    intro d hd
    rw [perm]
    exact hc d (by simp [n.marked r mark,hd])
  · intro hc d hd
    have : r.mark d = none := by simpa [n.marked r mark] using hd
    rw [← perm, ← hc (r.perm d), r.root_next d this, hc]

theorem finrank_C [Fintype V] :
    finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  · intro c c' e
    ext d
    rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
    exact congrFun e ⟨_, r.root_root _⟩
  · intro f
    let c d := f ⟨r.root d, r.root_root d⟩
    have hc : c ∈ n.C :=
      (n.mem_C r perm mark _).mpr fun d => congrArg f (Subtype.ext (r.root_root d))
    exact ⟨⟨c,hc⟩, funext fun d => congrArg f (Subtype.ext d.property)⟩

variable [NeZero b]

theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hi
    obtain rfl := (mark d i).mp hi
    change r.mark (r.root _) = _
    rw [mark]
    let c (d : Dart V) : ℚ := if r.root d = n.t (i+1) then 1 else 0
    have hc : c ∈ n.C := by rw [n.mem_C r perm mark]; simp [c,r.root_root]
    have he : c (r.perm (n.t i)) = c (n.t (i+1)) := by rw [perm]; exact h ⟨c,hc⟩ i
    have k : r.root (n.t (i+1)) = n.t (i+1) :=
      r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    simpa [c,k] using he
  · intro h c i
    have e : r.root (r.perm (n.t i)) = n.t (i+1) :=
      (mark _ _).mp (h _ i ((mark _ i).mpr rfl))
    rw [← perm, ← e, (n.mem_C r perm mark _).mp c.property]

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorSpec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A local certificate of small cuts: interface

A map is sparse up to `k` when simple minors have O(vertices + k) arcs.
If vertices have distinct bounded integer names we can partition them into
connected blocks such that, for a chosen shrink parameter `a`, across-block
darts are at most `(vertices + K * k) / a` and blocks have size at most `K`.
Importantly, this partition has a local certificate, i.e. is a function of
additional labels uniquely determined by radius-one tests. Label bits are
polylogarithmic in name space and shrink parameter; `K` polynomial in the
latter. A coarse version of this statement is `HasSeparator` below.

This will play the role of the genus-`g` canonically certified partition
in § "A uniquely certified surface separator" of *Exponential Approximate
Stabilizer Rank and Pauli Tests for Product States*, applicable both at the
bounded-patch scale and the intermediate (cutting-across-slabs) scale.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function


/-- Bounded-scale statement. -/
class HasSeparator : Prop where
  scheme (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e

/-! ## Related local certificates -/

class HasNames : Prop where
  names (M : ℕ) : Nonempty (NameScheme M)
  sums (M B : ℕ) : Nonempty (SumScheme M B)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_DiskSpec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interfaces for disk theorems

* `HasOpenLift`: ordering exposed stubs for substitution
* `SparseGenus`: sparse minors from low rank
* `HasPanelCert`: locally certifiable disk/terminals

-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)

class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none

def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩

def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega


section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    (R).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]

theorem each_iff (i : Fin b) :
    (∃! d, (R).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

end Criterion

def count (P : Port → Prop) := Nat.card (Subtype P)

theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2

def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)

def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)

def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1

def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)

def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))

section Data

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v

variable (hi : Injective name)
local notation "R" => runs G t name hi
local notation "E" => view G t name

include hi

theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate (E c v)) ↔ c = fun v p => (R).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun ((R).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact (R).valid (v,p)

theorem gen_unique : ∃! c, ∀ v, Generate (E c v) := by
  simp [generate_iff G t name hi]

end Data

variable (N : NameScheme M) (S : SumScheme M 5)

abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet

set_option exponentiation.threshold 1100 in
theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port]
  let u := M+b+2
  have hu : 2 ≤ u := by omega
  have h8 : 8*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ _ from Nat.pow_le_pow_left hu _)
  have hM : 8*M ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ u by omega) _)
  have hS := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _)
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4)
    (Nat.mul_le_mul hS hS))).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

variable [NeZero b]

local notation "Local" => Env (Option (Fin b) × alphabet N S b)

def project (e : Local) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)

structure Fill (e : Local) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))

def Accept (e : Local) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

section Proof

variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

def loc (c : V → alphabet N S b) (v : V) : Local :=
  G.env (fun x => (t x,c x)) v

include hr

local notation "L" => loc N S G t

theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c, ∀ v, Fill N S (L c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  have hi : Injective name := (N.sound G _ hu n hn).2.1
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.1) = a := ua _ fun v => (hc v).lhs
  have hb' : (fun v => (c v).2.2.2) = b' := ub _ fun v => (hc v).rhs
  rw [← ha', ← hb']

end Proof

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}

theorem Flow.pair {l : List (Dart V)} {x y : Dart V → ℚ}
    (hx : G.Flow l x) (hy : G.Flow l y) : G.Flow l (Map.pair x y) := by
  constructor
  · intro v
    ext <;> simp [Map.pair, Prod.fst_sum, Prod.snd_sum, hx.sum, hy.sum]
  · intro d hd
    simp [Map.pair, hx.neg d hd, hy.neg d hd]

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d

  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))

theorem Routing.openLift {l : List (Dart V)} (r : G.Routing l) (hl : l.Nodup) :
    G.OpenLift l := by
  intro u hu hb
  obtain ⟨f,rfl⟩ := exists_assign hl u hu
  let x d := (f d).1
  let y d := (f d).2
  change (l.map (pair x y)).sum = 0 at hb
  rw [list_sum_pair] at hb
  have hx : (l.map x).sum = 0 := congrArg Prod.fst hb
  have hy : (l.map y).sum = 0 := congrArg Prod.snd hb
  exact ⟨_, (r.flow x hx).pair (r.flow y hy),
    List.map_congr_left fun d hd => Prod.ext (r.agree x d hd) (r.agree y d hd),
    r.area_eq _ _ hx hy⟩


namespace Route

abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)

/-- A partial merger of vertices on `s`. The boundary list `l` still
includes both darts of any internal edges not used for merging. -/
structure Partial (G : Map V) (s : Finset V) (l : List (Dart V)) (R : Endo V) : Prop where
  nodup : l.Nodup
  inside (d) : d ∈ l → d.1 ∈ s
  used (d : Dart V) : d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree (x) (d : Dart V) : d.1 ∉ s ∨ d ∈ l → R x d = x d
  neg (x) (d) : x (G.flip d) = - x d → R x (G.flip d) = - R x d
  sum (x) : (l.map x).sum = 0 → ∀ v ∈ s, ∑ p, R x (v,p) = 0
  areas (x y) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    ∑ v ∈ s, vertexArea (pair (R x) (R y)) v = area (l.map (pair x y))

theorem partial_empty (G : Map V) : Partial G ∅ [] .id where
  nodup := by simp
  inside := by simp
  used := by simp
  agree _ _ _ := rfl
  neg _ _ h := h
  sum := by simp
  areas := by simp


theorem partial_singleton (G : Map V) (v : V) :
    Partial G {v} (List.ofFn fun p => (v,p)) .id where
  nodup := List.nodup_ofFn.mpr fun _ _ => congrArg Prod.snd
  inside := by
    intro d hd
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hd
    exact Finset.mem_singleton_self _
  used := by
    rintro ⟨u,p⟩ h hp
    have : u = v := Finset.mem_singleton.mp h
    subst u
    exact (hp (List.mem_ofFn.mpr ⟨p,rfl⟩)).elim
  agree _ _ _ := rfl
  neg _ _ h := h
  sum x hx := by
    rw [List.map_ofFn, List.sum_ofFn] at hx
    simpa using hx
  areas x y _ _ := by rw [Finset.sum_singleton]; rfl

variable {s : Finset V} {R : Endo V}

/-- Rotate the boundary to start at the edge used to merge. -/
theorem Partial.rotate {l k : List (Dart V)}
    (h : Partial G s (l ++ k) R) : Partial G s (k ++ l) R := by
  have p : (k ++ l).Perm (l ++ k) := List.perm_append_comm
  refine ⟨p.symm.nodup h.nodup, fun d hd => h.inside d (p.mem_iff.mp hd),
    fun d i o => h.used d i (mt p.mem_iff.mpr o),
    fun x d hd => h.agree x d (hd.imp_right p.mem_iff.mp),
    h.neg, fun x hx => h.sum x ((p.map x).sum_eq.symm.trans hx), ?_⟩

  intro x y hx hy
  replace hx := (p.map x).sum_eq.symm.trans hx
  replace hy := (p.map y).sum_eq.symm.trans hy
  rw [h.areas x y hx hy, List.map_append, List.map_append]
  apply area_cycle
  rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
  rfl

theorem Partial.front {l : List (Dart V)} (h : Partial G s l R)
    (d : Dart V) (hs : d.1 ∈ s) (hcross : (G.flip d).1 ∉ s) :
    ∃ k, Partial G s (d::k) R := by
  have hd : d ∈ l := by
    by_contra hnot
    exact hcross (h.used d hs hnot).1
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hd
  exact ⟨_, h.rotate⟩

section Merge

variable [DecidableEq V]

def setEdge (d e : Dart V) (l : List (Dart V)) : Endo V where
  toFun x a :=
    if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a
  map_add' x y := by
    have h : (l.map (x+y)).sum = (l.map x).sum + (l.map y).sum := List.sum_map_add
    funext a
    simp only [Pi.add_apply, h]
    split
    · abel
    · split <;> rfl
  map_smul' c x := by
    have h : (l.map (c • x)).sum = c • (l.map x).sum := List.sum_map_mul_left ..
    funext a
    simp only [Pi.smul_apply, h, RingHom.id_apply]
    split
    · rw [smul_neg]
    · split <;> rfl

theorem Partial.insert (d e : Dart V) (hflip : G.flip d = e)
    (hout : e.1 ∉ s)
    (l k : List (Dart V))
    (hs : Partial G s (d::l) R)
    (he : Partial G {e.1} (e::k) .id) :
    Partial G (insert e.1 s) (l ++ k) (R.comp (setEdge d e l)) := by
  have hd : d.1 ∈ s := hs.inside d (by simp)
  have hne : e ≠ d := by rintro rfl; contradiction
  have hflip' : G.flip e = d := by rw [← hflip, flip_flip]
  obtain ⟨hdl,hnl⟩ := List.nodup_cons.mp hs.nodup
  obtain ⟨hek,hnk⟩ := List.nodup_cons.mp he.nodup
  have lin (a) (ha : a ∈ l) := hs.inside a (List.mem_cons_of_mem _ ha)
  have kin (a) (ha : a ∈ k) : a.1 = e.1 :=
    Finset.mem_singleton.mp (he.inside a (List.mem_cons_of_mem _ ha))
  have kout (a) (ha : a ∈ k) : a.1 ∉ s := by rwa [kin a ha]
  let z := setEdge d e l
  have ze x a : z x a =
      if a = d then -(l.map x).sum else if a = e then (l.map x).sum else x a := rfl
  have zl x a (ha : a ∈ l) : z x a = x a := by
    rw [ze, ite_eq_right (by rintro rfl; contradiction), ite_eq_right]
    rintro rfl
    exact hout (lin _ ha)
  have zk x a (ha : a ∈ k) : z x a = x a := by
    rw [ze, ite_eq_right (by rintro rfl; exact kout _ ha hd), ite_eq_right (by rintro rfl; contradiction)]

  let u := R.comp z
  have zld x : ((d::l).map (z x)).sum = 0 := by
    rw [List.map_cons, List.sum_cons, List.map_congr_left (zl x), ze,
      ite_eq_left rfl, neg_add_cancel]
  have uk x a (ha : a ∈ k) : u x a = x a :=
    (hs.agree _ _ (.inl (kout _ ha))).trans (zk _ _ ha)
  have uke x (hb : ((l++k).map x).sum = 0) : ((e::k).map (u x)).sum = 0 := by
    have ue : u x e = (l.map x).sum :=
      (hs.agree (z x) e (.inl hout)).trans (by rw [ze, ite_eq_right hne, ite_eq_left rfl])
    simpa [List.map_congr_left (uk x), ue] using hb
  constructor
  · exact List.nodup_append.mpr ⟨hnl,hnk,fun a ha b hb eq => kout a (eq ▸ hb) (lin a ha)⟩
  · intro a ha
    rcases List.mem_append.mp ha with hl|hk
    · exact Finset.mem_insert_of_mem (lin _ hl)
    · simp [kin _ hk]
  · intro a ha hm
    by_cases had : a = d
    · subst a
      simpa [hflip] using hne
    by_cases hae : a = e
    · subst a
      exact ⟨by rw [hflip']; exact Finset.mem_insert_of_mem hd, hflip'.symm ▸ hne.symm⟩
    simp only [List.mem_append, not_or] at hm
    rcases Finset.mem_insert.mp ha with ha|ha
    · obtain ⟨i,j⟩ := he.used a (Finset.mem_singleton.mpr ha) (by simp [hae, hm.2])
      exact ⟨by simp [Finset.mem_singleton.mp i], j⟩

    · obtain ⟨i,j⟩ := hs.used a ha (by simp [had, hm.1])
      exact ⟨Finset.mem_insert_of_mem i, j⟩
  · rintro x a (ha|ha)
    · simp only [Finset.mem_insert, not_or] at ha
      exact (hs.agree (z x) a (.inl ha.2)).trans
        (by rw [ze, ite_eq_right (by rintro rfl; exact ha.2 hd), ite_eq_right (by rintro rfl; exact ha.1 rfl)])
    · rcases List.mem_append.mp ha with hl|hk
      · exact (hs.agree _ _ (.inr (by simp [hl]))).trans (zl _ _ hl)
      · exact uk _ _ hk
  · intro x a hx
    refine hs.neg (z x) a ?_
    rw [ze, ze]
    by_cases had : a = d
    · subst a
      simp [hflip,hne]
    by_cases hae : a = e
    · subst a
      simp [hflip',hne]
    have nd : G.flip a ≠ d := fun h => hae (G.involutive.injective (h.trans hflip'.symm))
    have ne : G.flip a ≠ e := fun h => had (G.involutive.injective (h.trans hflip.symm))
    simp [had,hae,nd,ne,hx]
  · intro x hx v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact he.sum _ (uke _ hx) _ (Finset.mem_singleton_self _)
    · exact hs.sum _ (zld _) _ h

  · intro x y hx hy
    rw [Finset.sum_insert hout, add_comm]
    have al := hs.areas _ _ (zld x) (zld y)
    have ak := he.areas _ _ (uke x hx) (uke y hy)
    have drop {p : Dart V} {L : List (Dart V)} {X Y : Dart V → ℚ}
        (hX : ((p::L).map X).sum = 0) (hY : ((p::L).map Y).sum = 0)
        (eX : ∀ a ∈ L, X a = x a) (eY : ∀ a ∈ L, Y a = y a) :
        area ((p::L).map (pair X Y)) = area (L.map (pair x y)) := by
      have h : ((p::L).map (pair X Y)).sum = 0 := by rw [list_sum_pair,hX,hY]; rfl
      rw [List.map_cons,List.sum_cons] at h
      rw [List.map_cons, area_cons_closed _ _ h,
        List.map_congr_left (g := pair x y) (fun a ha => Prod.ext (eX a ha) (eY a ha))]
    rw [drop (zld x) (zld y) (zl x) (zl y)] at al
    rw [drop (uke x hx) (uke y hy) (uk x) (uk y), Finset.sum_singleton] at ak
    rw [List.map_append, area_append_closed]
    · exact congrArg₂ _ al ak
    · rw [← List.sum_append, ← List.map_append, list_sum_pair, hx, hy]
      rfl


end Merge

theorem partial_univ [Fintype V] (conn : G.Preconn) :
    ∃ l R, Partial G Finset.univ l R := by
  classical
  cases isEmpty_or_nonempty V
  · rw [Finset.univ_eq_empty]
    exact ⟨_,_,partial_empty G⟩
  let v : V := Classical.ofNonempty
  let T := Finset.univ.filter fun s => v ∈ s ∧ ∃ l R, Partial G s l R
  have ne : T.Nonempty := ⟨{v}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton_self _, _,_,partial_singleton G v⟩⟩
  obtain ⟨s,hs,hmax⟩ := T.exists_max_image Finset.card ne
  obtain ⟨hv,l,R,hp⟩ := (Finset.mem_filter.mp hs).2
  have all : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    refine (conn v w).induct (P := (· ∈ s)) hv ?_
    intro u i hu
    by_contra hout
    let d := (u,i)
    let e := G.flip d
    obtain ⟨l, hl⟩ := hp.front d hu hout
    have hx : (G.flip e).1 ∉ ({e.1} : Finset V) := by
      rw [show G.flip e = d from G.flip_flip d, Finset.mem_singleton]
      exact fun h => hout (h ▸ hu)
    obtain ⟨k,hk⟩ := (partial_singleton G e.1).front e (Finset.mem_singleton_self _) hx
    have h := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_insert_of_mem hv, _,_, Partial.insert d e rfl hout l k hl hk⟩)
    rw [Finset.card_insert_of_notMem hout] at h
    omega
  exact ⟨l,R,all ▸ hp⟩


end Route

namespace Route

def wipe (p : Dart V → Prop) [DecidablePred p] : Endo V where
  toFun x d := if p d then x d else 0
  map_add' x y := by funext d; by_cases h : p d <;> simp [h]
  map_smul' c x := by funext d; by_cases h : p d <;> simp [h]

end Route


theorem exists_routing [Finite V] (conn : G.Preconn)
    (p : Dart V → Prop) (fixed : ∀ d, p d → G.flip d = d) :
    ∃ l, l.Nodup ∧ (∀ d, d ∈ l ↔ p d) ∧ Nonempty (G.Routing l) := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨l,R,h⟩ := Route.partial_univ conn
  let l' := l.filter (p ·)
  have mem d : d ∈ l' ↔ p d := by
    simp only [l', List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun pd => ⟨?_, pd⟩⟩
    by_contra hd
    exact (h.used d (Finset.mem_univ _) hd).2 (fixed d pd)
  let Z := Route.wipe p
  have Z_def x d : Z x d = if p d then x d else 0 := rfl
  have sumZ x : (l.map (Z x)).sum = (l'.map x).sum := sum_map_ite_filter p l x
  refine ⟨l', h.nodup.filter _, mem, ⟨R.comp Z, ?_, ?_, ?_⟩⟩
  · intro x d hd
    exact (h.agree _ _ (.inr (List.mem_filter.mp hd).1)).trans (ite_eq_left ((mem d).mp hd))
  · intro x hb
    constructor
    · intro v
      exact h.sum (Z x) ((sumZ x).trans hb) _ (Finset.mem_univ _)
    · intro d hd
      have ne := mt (mem d).mpr hd
      have nf : ¬p (G.flip d) := by
        intro hf
        have : d = G.flip d := (G.flip_flip d).symm.trans (fixed _ hf)
        exact ne (by rwa [this])
      exact h.neg _ _ (by rw [Z_def, Z_def, ite_eq_right ne, ite_eq_right nf, neg_zero])

  · intro x y hx hy
    rw [totalArea_eq]
    refine (h.areas _ _ ((sumZ x).trans hx) ((sumZ y).trans hy)).trans ?_
    rw [show pair (Z x) (Z y) = (fun d => if p d then pair x y d else 0) by
      funext d
      unfold pair
      rw [Z_def,Z_def]
      split <;> rfl]
    exact area_map_ite_filter p l _

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem HasOpenLift.assemblyStep : HasOpenLift where
  order G h S fixed := by
    obtain ⟨l,hl,mem,⟨r⟩⟩ := Map.exists_routing h S fixed
    refine ⟨l.length, l.get, hl.injective_get, ?_, ?_⟩
    · intro d
      rw [← mem]
      exact (List.mem_iff_get).symm
    · rw [List.ofFn_get]
      exact r.openLift hl

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_Final
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Modular tensor diagonal: final step

The contradiction needs no optimization of parameters: both phases work
pointwise at every sufficiently large scale and preserve dependence on the
entire input (compression itself may be nonconstructive). Thus after doing
both phases we can set the input by diagonalization.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_GrammarStep
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A round on a bundle

All slabs use the same public gate and parameters. We analyze the catalog
outputs jointly; the volume filter in the new gate ensures we come from
old accepted structural configurations within the volume bound. In going
forward we can restrict to those inputs because any nonzero contribution
comes from a lift, on which the old volume bound is assumed. Even at
zero input weight (e.g. empty numerical lift), the clipped evaluation
holds for the whole fiber.

This file is also where we pay for unions over all data and configurations.
Finally we give the schedule for iterating, verify all asymptotic
inequalities, and assemble the compressor.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

/-! ## The round schedule -/

namespace Params

variable (p : Params)

/-- Area allowance per slab, after `r` rounds. -/
def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m

/-! ## Iteration

All schedules depend only on parameters and round. We iterate simultaneously
over a library of slabs, but require the inequalities for *any* bundle from
that library.
-/

/-! ## Comparing costs at large scales -/

open Filter

end Params
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostNetwork
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed verification of traces

We are constructing the diagonalizing host. The state guessed at each
processor will include blocks of records; the global specifications
include sorting and scanning copies of the distributed records. We need
the host tensors to check these specs from data in their immediate
neighborhoods, at bounded costs, and with unique trace witnesses.

Here we formalize this for **networks**. Each layer is given by
an update rule on each entry which can peek at the partner (index
toggling one bit). Records are distributed in blocks at processors
of the hypercube, so layer correctness is checkable locally.

Our networks:

* distributed Batcher sorting from the VP vs VNP release;
* cyclic shift to access predecessor (so we can verify a recurrence
  in a scan of the array).

Thus the traces and their verification can be very simple: logarithmic
or squared-logarithmic layers and direct checks of each update.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec Batcher
variable {s : Scale} {α : Type} {b h : ℕ}

/-! ## Layout -/

theorem xorBit_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (xorBit j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  simp [xorBit, partner, Nat.testBit_two_pow]

theorem site_neighbor (p : s.pid) (j : Fin s.L) :
    site s (s.neighbor p j) = xorBit j (site s p) := by
  apply pos_ext
  intro t ht
  rw [xorBit_bit, site_testBit _ _ ht, site_testBit _ _ ht]
  rcases j with ⟨j, hj⟩
  by_cases h : j = t
  · subst j; simp [Scale.neighbor]
  · simp [Scale.neighbor, Ne.symm h, h]

variable {σ : Type} {w k : ℕ} {S : Signals σ}

def partnerIndex (s : Scale) (h : ℕ) (j : Fin (s.L+h)) (i : Pos h) : Dir s × Pos h :=
  if hj : j.val < h then (none, xorBit ⟨_, hj⟩ i)
  else (some ⟨j.val-h, by omega⟩, i)

theorem xorBit_slot (p : s.pid) (i : Pos h) (j : Fin (s.L+h)) :
    xorBit j (slot s h (p, i)) =
      slot s h (look p (partnerIndex s h j i).1, (partnerIndex s h j i).2) := by
  apply Fin.ext
  change partner _ _ = _
  rw [slot_val, slot_val]
  unfold partnerIndex
  split
  · rename_i hj
    exact partner_local _ i.isLt hj
  · rename_i hj
    simp only [look, Option.elim_some, site_neighbor]
    exact partner_cross _ i.isLt (le_of_not_gt hj)

/-! ## Networks -/

namespace Net

def output (N : Net b α) (x : Block b α) : Block b α :=
  N.run x (Fin.last _)

variable (N : Net (s.L+h) α)

/-! ### Verification costs

With accessor costs bounded by `k` and update result bit costs bounded by `j`
(under these costs), the following suffices to check correctness.
-/

def testCost (c : Codec α) (k j : ℕ) :=
  2^h * (c.len * (k+k+2) + 1) + N.depth * (2^h * (c.len * (k+j+2)+1) + 1) + 1

variable {c : Codec α}

/-- Cheap update rule (at processor `p`). -/
def Quick (c : Codec α) (w : ℕ) (S : Signals σ) (p : σ → s.pid) (k j : ℕ) : Prop :=
  ∀ t i (f g : σ → α), c.Easy w S k f → c.Easy w S k g →
    c.Easy w S j (fun x => N.upd t (slot s h (p x, i)) (f x) (g x))

end Net

/-! ## Sorting -/

@[no_expose] def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  dir t := ((layers b).get t).j
  upd t i x y := if ((layers b).get t).minSel i then min x y else max x y
  run := logbook
  zero := logbook_first
  succ x t i := congrFun (logbook_succ x t) i

section
variable [LinearOrder α]

theorem sorter_output (x : Block b α) :
    (sorter b α).output x = sort b true x :=
  logbook_last x

theorem sorter_depth (b : ℕ) (α : Type) [LinearOrder α] :
    (sorter b α).depth ≤ b ^ 2 :=
  length_layers _

theorem sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact sort_monotone ..

theorem sorter_sum {A : Type*} [AddCommMonoid A] (x : Block b α) (f : α → A) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using ((sort_perm b true x).map f).sum_eq

theorem sorter_eq_iff (x : Block b α) : (sorter b α).output x = x ↔ Monotone x := by
  refine ⟨fun h => h ▸ sorter_monotone x, fun hx => ?_⟩
  rw [sorter_output]
  exact List.ofFn_injective ((sort_perm b true x).eq_of_pairwise' (r := (· ≤ ·))
    (List.pairwise_ofFn.mpr (fun _ _ h => sort_monotone _ _ h.le))
    (List.pairwise_ofFn.mpr (fun _ _ h => hx h.le)))

end

/-! ## Cyclic shift -/

namespace Shift

open Classical

theorem owe_xor_iff (i : Pos b) (t : Fin b) {j : ℕ} (hj : j ≤ t.val) :
    Owe (xorBit t i) j ↔ Owe i j := by
  unfold Owe
  refine forall_congr' fun a => imp_congr_right fun ha => ?_
  simp [xorBit_bit, (ha.trans_le hj).ne']

theorem source_succ (t : Fin b) (i : Pos b) :
    source (t.val+1) i = if Owe i t then source t (xorBit t i) else source t i := by
  split
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj, xorBit_bit]
    rcases lt_trichotomy j t.val with h|h|h
    · simp [h, h.ne', show j < t.val+1 by omega, owe_xor_iff i t h.le]
    · subst j; simp [hi]
    · simp [h.ne, not_lt_of_ge h.le, show ¬ j < t.val+1 by omega]
  · rename_i hi
    apply pos_ext; intro j hj
    rw [source_test _ _ hj, source_test _ _ hj]
    by_cases h : j = t.val
    · subst j; simp [hi]
    · simp only [show (j < t.val+1) = (j < t.val) by exact propext (by omega)]

end Shift

open Shift

open Classical in
@[no_expose] def shift (b : ℕ) (α : Type) : Net b α where
  depth := b
  dir t := t
  upd t i a y := if Owe i t then y else a
  run x t i := x (source t i)
  zero x := by funext i; simp [source_zero]
  succ x t i := by
    change x (source (t.val+1) i) = _
    rw [source_succ, apply_ite x]
    rfl

theorem shift_depth (b : ℕ) (α : Type) : (shift b α).depth = b := by unfold shift; rfl

theorem shift_output (x : Block b α) (i : Pos b) :
    (shift b α).output x i = x (prev i) :=
  congrArg x (source_last i)

theorem shift_quick {p : σ → s.pid} (hp : s.pidCodec.Easy w S k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w S p k ((s.L+h)*(k+2)+k+k+1) := by
  classical
  intro t i f g hf hg
  exact Easy.ite ((test_owe hp i t.val).mono (Nat.mul_le_mul_right _ t.isLt.le)) hg hf

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostCargo
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

abbrev letterCodec := ((addrCodec s).prod (amtCodec s)).equiv (letterEquiv s)

variable {s}

namespace Letter

def rank (l : Letter s) :=
  toLex ((addrCodec s).encNat l.addr, (amtCodec s).encNat l.amt)

instance instLinearOrder : LinearOrder (Letter s) :=
  LinearOrder.lift' rank (fun _ _ h =>
    let h1 := Prod.mk.inj (toLex.injective h)
    (letterEquiv s).injective <| Prod.ext
      ((addrCodec s).encNat.injective h1.1)
      ((amtCodec s).encNat.injective h1.2))

theorem key_mono {l m : Letter s} (h : l ≤ m) :
    (addrCodec s).encNat l.addr ≤ (addrCodec s).encNat m.addr :=
  Prod.Lex.monotone_fst l.rank m.rank h

theorem addr_middle {l m n : Letter s} (hl : l ≤ m) (hn : m ≤ n) (e : l.addr = n.addr) :
    l.addr = m.addr :=
  (addrCodec s).encNat.injective (le_antisymm (key_mono hl) (by rw [e]; exact key_mono hn))

end Letter

instance instFiniteLetter (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom


namespace Cargo

abbrev bundleCodec (s : Scale) : Codec (Bundle s) := (letterCodec s).prod (accCodec s)

open Classical

section Running
variable (a : Block (b s) (Letter s))

theorem reset_left (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : j < i) :
    (a i).addr ≠ (a j).addr := by
  change j.val < i.val at hj
  have hi : i.val ≠ 0 := by omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| e.trans <| Letter.addr_middle (ha (show j.val ≤ (prev i).val by omega))
    (ha (show (prev i).val ≤ i.val by omega)) e.symm

theorem recurrence (ha : Monotone a) (i) :
    (running a i).val = (a i).amt.val +
      (if Cut i (a i) (a (prev i)) then 0 else (running a (prev i)).val) := by
  calc
    _ = (a i).amt.val + ∑ j, if j < i then charge (a j) (a i).addr else 0 := by
      dsimp only [running]
      have h := Fintype.sum_ite_eq' i (fun _ => (a i).amt.val)
      rw [← h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with e|rfl|e
      · simp [e, e.le, e.ne]
      · simp [charge_self]
      · simp [not_lt_of_ge e.le, not_le_of_gt e, e.ne']
    _ = _ := by
      congr 1
      split
      next hc =>
        refine Finset.sum_eq_zero fun j _ => ?_
        split
        next hj => exact charge_eq_zero _ (reset_left a ha hc hj)
        next => rfl
      next hn =>
        unfold Cut at hn
        push Not at hn
        have hp : (prev i).val = i.val - 1 := ite_eq_right hn.1
        dsimp only [running]
        refine Finset.sum_congr rfl fun j _ => ?_
        have he : j < i ↔ j ≤ prev i := show j.val < i.val ↔ j.val ≤ (prev i).val by omega
        simp only [he, hn.2]

theorem reset_right (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) {j} (hj : prev i < j) :
    (a (prev i)).addr ≠ (a j).addr := by
  change (prev i).val < j.val at hj
  by_cases hi : i.val = 0
  · have hp : (prev i).val = 2^(b s) - 1 := ite_eq_left hi
    omega
  have hp : (prev i).val = i.val - 1 := ite_eq_right hi
  intro e
  exact hc.resolve_left hi <| (Letter.addr_middle (ha (show (prev i).val ≤ i.val by omega))
    (ha (show i.val ≤ j.val by omega)) e).symm

theorem total_at_cut (ha : Monotone a) {i}
    (hc : Cut i (a i) (a (prev i))) :
    (running a (prev i)).val = ∑ j, charge (a j) (a (prev i)).addr := by
  dsimp only [running]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (charge_eq_zero _ (reset_right a ha hc (not_le.mp ‹_›))).symm

theorem steps_iff (ha : Monotone a) (z : Block (b s) (Acc s)) :
    (∀ i, Step i (a i, z i) (a (prev i), z (prev i))) ↔
      z = running a ∧ ∀ d, ∑ i, charge (a i) d ≤ limit d := by
  constructor
  · intro h
    have e : z = running a := by
      funext i
      induction i using (wellFounded_lt (α := Pos (b s))).induction with
      | _ i ih =>
        apply Subtype.ext
        refine (h i).1.trans ?_
        rw [recurrence _ ha]
        dsimp only
        split
        · rfl
        next hn =>
          have hi : i.val ≠ 0 := fun he => hn (Or.inl he)
          have hp : (prev i).val = i.val - 1 := ite_eq_right hi
          rw [ih (prev i) (show (prev i).val < i.val by omega)]
    refine ⟨e, ?_⟩
    subst z
    intro d
    by_cases hd : ∃ j, d = (a j).addr
    · obtain ⟨i, hc, rfl⟩ := exists_cut a hd
      rw [← total_at_cut a ha hc]
      exact (h i).2 hc
    · rw [Finset.sum_eq_zero (fun j _ => charge_eq_zero _ (fun he => hd ⟨j, he⟩))]
      exact limit_nonneg _
  · rintro ⟨rfl, h⟩ i
    exact ⟨recurrence a ha i, fun hc => (total_at_cut a ha hc).le.trans (h _)⟩

end Running

/-! ## Certificate -/

abbrev sortNet (s : Scale) := sorter (s.L + ch s) (Letter s)
abbrev shiftNet (s : Scale) := shift (s.L + ch s) (Bundle s)

section
variable (x : s.pid → CargoBlock s)

def sorted := (sortNet s).output (flatten s _ x)

def totals := (flatten s _).symm (running (sorted x))

theorem fits_sorted :
    (∀ d, ∑ i, charge (sorted x i) d ≤ limit d) ↔ Fits x := by
  have e d : ∑ i, charge (sorted x i) d = ∑ p, ∑ i, charge (x p i) d :=
    (sorter_sum _ (charge · d)).trans (sum_flatten x (charge · d))
  simp only [e, Fits]

end
end Cargo

/-! ## Complexity -/

section

variable (s) (w : ℕ)

set_option maxRecDepth 4000000 in
theorem fast_addr : (addrCodec s).Fast w (s.B (10^612)) :=
  ((fast_box s w).sum ((fast_fin 3).sum (fast_word_fin w s.L))).mono (by
    rw [show Nat.clog 2 3 = 2 by decide]
    exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 611) (instOfNatNat (nat_lit 611))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0)
    (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 3) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true
    (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 15)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s
    (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 612) (instOfNatNat (nat_lit 612))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

namespace Cargo

theorem sort_depth : (sortNet s).depth ≤ (b s)^2 := sorter_depth ..
theorem sh_depth : (shiftNet s).depth ≤ b s := (shift_depth ..).le

end Cargo
end

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem bit_threshold {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Bit w S k (fun a => threshold (d a)) := by
  refine (hd (Sum.inl (Sum.inr (Sum.inl ())))).congr (fun a => ?_)
  cases d a <;> rfl

theorem digits_limit {d : σ → Addr s} (hd : (addrCodec s).Easy w S k d) :
    Digits w S (k+1) (fun a => limit (d a)) :=
  fun i => (bit_threshold hd).map (fun b => (b.toNat : ℤ).testBit i)

theorem easy_letter_iff {f : σ → Letter s} :
    (letterCodec s).Easy w S k f ↔
      (addrCodec s).Easy w S k (fun a => (f a).addr) ∧
      (amtCodec s).Easy w S k (fun a => (f a).amt) :=
  easy_equiv_iff.trans easy_prod_iff

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostPacket
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

variable {s}

/-! ## Casting admissibility (except sorting) as cargo -/

/-- Notes, specials, requests. -/
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

set_option maxRecDepth 4000000 in
def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests_le s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
    (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

/-- The letters at one site. -/
def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)

def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d

theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]

def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2

def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)

theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt, -Fintype.sum_option, -Finset.sum_boole]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    exact if_congr Iff.rfl rfl rfl

set_option maxRecDepth 4000000 in
theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
    (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s
    (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))
    (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak
    (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))
    (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests_le s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
    (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, ite_eq_right hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega

theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _

end

/-! ## Complexity -/

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

abbrev queueNet := sorter (s.L + qh s) (Packet s)

variable {s}

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

/-! ## Global cable compatibility -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable {s : Scale}

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

/-! ## Legal payloads -/

set_option maxRecDepth 4000000 in
def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by 
                                        exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e

theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩

theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j

open Recut

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)

/-! ## Checking the count -/

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h

theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he

theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]

theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    simp
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _

/-! ## Matching counts -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩

theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact ite_eq_left a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

end Session
end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

set_option exponentiation.threshold 6000

set_option maxRecDepth 4000000 in
theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerLen s)
    (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerLen s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.Header s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.headerCodec s))
    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.header_len s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3)
    (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)))))

theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)

set_option maxRecDepth 4000000 in
theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h : Fintype.card s.Wiring ≤ Fintype.card (s.pid → s.Cables) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  simp only [Scale.pid, Scale.Cables, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  change (s.D+1)*(((2^s.n)^s.L)^s.N) ≤ _
  exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 2)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true
    (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.n s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 2) (nat_lit 1)
    (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_N s)))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z)))
    (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 1) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.z) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000)))))))

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator

open Finset

variable {V I : Type}
structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v

theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _

variable [DecidableEq I] [Fintype V]

def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

variable {G : Map V} {n p : V → I}

theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩

theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => ite_eq_right (not_exists.mp hn d)
  omega

variable [Fintype I]

def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j

def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i

/-- Predicate isolating the sufficient properties of a round. -/
structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i

variable {f : I → I} {Q : ℕ}

theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi

theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [ite_eq_left hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]

theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)

theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp

theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]

theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1

theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl

theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add

  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp

theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [ite_eq_left ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [ite_eq_right ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega

theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]

  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)

theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp

theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [ite_eq_right e, add_zero]
    split <;> omega

theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [ite_eq_right hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, ite_eq_right hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le

  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega

/-! ## Iterating -/

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}

namespace Parent

variable {M : ℕ}

variable {G : Map V}
  {root : V → Bool}

inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)

theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩

variable {s wt : V → ℕ}

/-! ## Names by intervals -/

variable {n : V → ℕ}

theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega

/-! ## Packaging the local certificates -/

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorBlock
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling block rules with aggregates to local tests

At a given connected partition, we wish to assign a header to each block
uniquely determined by equations involving certain totals in the block. A
vertex's contribution may depend on block names and headers at itself and
neighbors.

We compile the system into local constraints on auxiliary vertex-level
labels. Replicate headers on blocks, and use sum certificates via the
leaders in the induced maps of the blocks.

Even absent blocks have equations in the semantics; this doesn't entail
cost as there the aggregates are zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function Finset

namespace Block

variable {M : ℕ} {V A : Type}

/-- Restrict to one's block: ignore external edges (replace by stubs). -/
def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩

variable {G : Map V} {n p : V → Fin M}

theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩

section aggregate
variable {B : ℕ} (S : SumScheme M B)

def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)

def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)

end aggregate

/-- A system of equations for the headers. -/
structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop

variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)

def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s

def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0

def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)

end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A bounded-arity decision rule

To find a heavy candidate among the neighbors of a block—to decide to
which other block to attach it—we need not record the entire histogram of
neighbor names. Any candidate whose edge weight is more than 1/1024 of
degree appears among just 1024 quantiles. A quantile claim needs just two
additive stats. We'll also count edges to the candidate *that meet the
eligibility condition* (earlier survivor).

The round's decisions are unique by priority-order triangularity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Finset

variable {M : ℕ}

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i

def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j

def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)

theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec

  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)

theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)

variable {G p Q} {f : Fin M → Fin M}

theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]

theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega

theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)

theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.instFiniteConfig _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

open Classical in
def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p (h ∘ p)

theorem totalVol (i) : total G p Q h i none = vol p i := rfl

open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl

theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]

theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl

theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [ite_eq_left]; rfl
  · exact fun _ _ e => by rw [ite_eq_right]; exact e

theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [ite_eq_right]; exact fun e => hj e.1

theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl

theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))

/-! ## Local certificate -/

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)

theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)

variable [Numeric]

theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)

/-! ## Tree checks -/

theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩

theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩

/-! ## Header stats and checks -/

theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 24 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end


