-- Prove2me | Definitions.hex_5d.hex_4c.Def_DVChannels
-- name    : DVChannels
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:33:05.389208+00:00
-- url     : https://prove2.me/theorems/5d4c34c6-1ff6-530a-9d4c-8d6295ae5592
-- title:
--   Tensor chains, Weyl averages and controlled channels
-- statement:
--   These constructions index tensor powers by nested products and identify the output after regrouping factors. They include the normalized Bell state, the finite Weyl average, and the decomposition of a controlled channel into a mixture of conditional outputs.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Nonadditivity.BellOutput, Nonadditivity.ConjugateChannel, Nonadditivity.TensorPowers, Nonadditivity.BlockBell.

import Definitions.hex_12.hex_9e.Def_DelayedChannelData
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section

/- Nonadditivity.BellOutput -/
noncomputable section

namespace Nonadditivity.BellOutput

open Nonadditivity.Entropy
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The normalized maximally entangled vector. -/
def normalizedBellVector : ι × ι → ℂ :=
  (Real.sqrt (1 / (Fintype.card ι : ℝ)) : ℂ) • bellVector

theorem normalizedBellVector_normSq_sum :
    ∑ z : ι × ι, Complex.normSq (normalizedBellVector z) = 1 := by
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [normalizedBellVector, Pi.smul_apply, smul_eq_mul,
    Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by positivity :
      0 ≤ 1 / (Fintype.card ι : ℝ)), Fintype.sum_prod_type, bellVector]
  simp [hd]

/-- The Bell density matrix as a normalized rank-one Gram matrix. -/
def bellState : DensityMatrix (ι × ι) where
  matrix := Matrix.vecMulVec normalizedBellVector (star normalizedBellVector)
  positive := by
    let V : Matrix (ι × ι) Unit ℂ := Matrix.of fun z _ => normalizedBellVector z
    have h := Matrix.posSemidef_self_mul_conjTranspose V
    convert h using 1
    ext z w
    simp [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec]
  normalized := by
    rw [Matrix.trace_vecMulVec]
    have h := congrArg Complex.ofReal
      (normalizedBellVector_normSq_sum (ι := ι))
    simpa [dotProduct, map_sum, Complex.mul_conj] using h

theorem bellState_matrix :
    (bellState (ι := ι)).matrix =
      Matrix.vecMulVec normalizedBellVector (star normalizedBellVector) := rfl

/-- Entrywise conjugation of an actual unitary is an actual unitary. -/
def conjugateUnitary (U : unitary (Matrix ι ι ℂ)) : unitary (Matrix ι ι ℂ) :=
  ⟨(U : Matrix ι ι ℂ).map (starRingEnd ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · ext i j
      have h := congrArg (fun M : Matrix ι ι ℂ => star (M i j))
        (Unitary.coe_star_mul_self U)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_apply,
        Matrix.map_apply, Matrix.one_apply, map_sum, mul_comm] using h
    · ext i j
      have h := congrArg (fun M : Matrix ι ι ℂ => star (M i j))
        (Unitary.coe_mul_star_self U)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_apply,
        Matrix.map_apply, Matrix.one_apply, map_sum, mul_comm] using h⟩

end Nonadditivity.BellOutput

namespace Nonadditivity.BellOutput

open Nonadditivity.Entropy Nonadditivity.Channels
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

end Nonadditivity.BellOutput

end
end

section

/- Nonadditivity.ConjugateChannel -/
noncomputable section

namespace Nonadditivity.Entropy

open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end Nonadditivity.Entropy

namespace Nonadditivity.Channels.KrausChannel

open scoped Matrix ComplexOrder
open Nonadditivity.Entropy

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ο] [DecidableEq ο] [Fintype κ]

omit [DecidableEq ο] in
@[ext] theorem ext {T S : KrausChannel ι ο κ} (h : T.kraus = S.kraus) : T = S := by
  cases T
  cases S
  cases h
  rfl

end Nonadditivity.Channels.KrausChannel

end
end

section

/- Nonadditivity.TensorPowers -/
namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section

universe u

/-- Index type of a finite block, with the empty block the one-dimensional space. -/
def TensorChainIndex (ι : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => TensorChainIndex ι n × ι

instance tensorChainIndexFintype (ι : Type u) [Fintype ι] :
    (n : ℕ) → Fintype (TensorChainIndex ι n)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | n + 1 => by
    change Fintype (TensorChainIndex ι n × ι)
    letI := tensorChainIndexFintype ι n
    infer_instance

instance tensorChainIndexDecidableEq (ι : Type u) [DecidableEq ι] :
    (n : ℕ) → DecidableEq (TensorChainIndex ι n)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u + 1})
  | n + 1 => by
    change DecidableEq (TensorChainIndex ι n × ι)
    letI := tensorChainIndexDecidableEq ι n
    infer_instance

universe v

/-- Regroup a finite interleaved tensor index into its two tensor blocks. -/
def pairChainEquiv (ι : Type u) (μ : Type v) :
    (n : ℕ) → TensorChainIndex (ι × μ) n ≃ TensorChainIndex ι n × TensorChainIndex μ n
  | 0 =>
    { toFun := fun _ => (PUnit.unit, PUnit.unit)
      invFun := fun _ => PUnit.unit
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by rcases x with ⟨a,b⟩; cases a; cases b; rfl }
  | n + 1 =>
    { toFun := fun x =>
        let a := (pairChainEquiv ι μ n) x.1
        ((a.1, x.2.1), (a.2, x.2.2))
      invFun := fun x =>
        ((pairChainEquiv ι μ n).symm (x.1.1, x.2.1), (x.1.2, x.2.2))
      left_inv := fun x => by
        rcases x with ⟨a, ⟨i,j⟩⟩
        simp <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟨a,i⟩, ⟨b,j⟩⟩
        simp }

@[simp] theorem pairChainEquiv_succ_apply (ι : Type u) (μ : Type v) (n : ℕ)
    (a : TensorChainIndex (ι × μ) n) (i : ι) (j : μ) :
    pairChainEquiv ι μ (n + 1) (a, (i,j)) =
      (((pairChainEquiv ι μ n a).1, i), ((pairChainEquiv ι μ n a).2, j)) := rfl

@[simp] theorem pairChainEquiv_succ_symm_apply (ι : Type u) (μ : Type v) (n : ℕ)
    (a : TensorChainIndex ι n) (b : TensorChainIndex μ n) (i : ι) (j : μ) :
    (pairChainEquiv ι μ (n + 1)).symm ((a,i),(b,j)) =
      ((pairChainEquiv ι μ n).symm (a,b), (i,j)) := rfl

/-- The unique density matrix of the one-dimensional empty tensor block. -/
def emptyTensorState : DensityMatrix PUnit.{u + 1} where
  matrix := 1
  positive := Matrix.PosSemidef.one
  normalized := by simp [Matrix.trace_one]

/-- An actual finite tensor block of an arbitrary state family. -/
def DensityMatrix.tensorChain {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ρ : ℕ → DensityMatrix ι) : (n : ℕ) → DensityMatrix (TensorChainIndex ι n)
  | 0 => emptyTensorState
  | n + 1 => (tensorChain ρ n).tensor (ρ n)

end

end Nonadditivity.Entropy

namespace Nonadditivity.Channels.KrausChannel

open Nonadditivity.Entropy
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section

universe u v w

/-- The empty channel sends the unique one-dimensional input state to its unique output state. -/
def emptyTensorChannel :
    KrausChannel PUnit.{u + 1} PUnit.{v + 1} PUnit.{w + 1} where
  kraus := fun _ => Matrix.of fun _ _ => 1
  complete := by
    ext i j
    cases i
    cases j
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem emptyTensorChannel_output :
    emptyTensorChannel.{u,v,w}.output emptyTensorState.{u} = emptyTensorState.{v} := by
  apply Nonadditivity.Channels.densityMatrix_ext
  ext i j
  cases i
  cases j
  simp [output, map, emptyTensorChannel, emptyTensorState, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- The actual tensor block of a local Kraus-channel family. -/
def tensorChain {ι : Type u} {ο : Type v} {κ : Type w}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : ℕ → KrausChannel ι ο κ) :
    (n : ℕ) → KrausChannel (TensorChainIndex ι n) (TensorChainIndex ο n)
      (TensorChainIndex κ n)
  | 0 => emptyTensorChannel
  | n + 1 => (tensorChain T n).tensor (T n)

/-- Actual tensor blocks map actual product states to actual products of local outputs. -/
theorem tensorChain_output {ι : Type u} {ο : Type v} {κ : Type w}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : ℕ → KrausChannel ι ο κ) (ρ : ℕ → DensityMatrix ι) (n : ℕ) :
    (tensorChain T n).output (DensityMatrix.tensorChain ρ n) =
      DensityMatrix.tensorChain (fun j => (T j).output (ρ j)) n := by
  induction n with
  | zero => exact emptyTensorChannel_output
  | succ n ih =>
    change ((tensorChain T n).tensor (T n)).output
      ((DensityMatrix.tensorChain ρ n).tensor (ρ n)) =
        (DensityMatrix.tensorChain (fun j => (T j).output (ρ j)) n).tensor
          ((T n).output (ρ n))
    exact (tensor_output (tensorChain T n) (T n) (DensityMatrix.tensorChain ρ n) (ρ n)).trans
      (congrArg (fun q : DensityMatrix (TensorChainIndex ο n) =>
        q.tensor ((T n).output (ρ n))) ih)

end

end Nonadditivity.Channels.KrausChannel

end

section

/- Nonadditivity.BlockBell -/
noncomputable section

namespace Nonadditivity.BlockBell

open Nonadditivity.Entropy Nonadditivity.Channels
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

/-- Regrouping all input, output and Kraus labels gives the exact block
Kraus coefficient; no output-factorization property is assumed. -/
lemma tensorChain_paired_kraus {ι μ ο ν κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype ο] [DecidableEq ο] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [Fintype η]
    (T : ℕ → KrausChannel ι ο κ) (S : ℕ → KrausChannel μ ν η) (n : ℕ)
    (k : TensorChainIndex κ n × TensorChainIndex η n)
    (a : TensorChainIndex ο n × TensorChainIndex ν n)
    (b : TensorChainIndex ι n × TensorChainIndex μ n) :
    (KrausChannel.tensorChain (fun j => (T j).tensor (S j)) n).kraus
      ((pairChainEquiv κ η n).symm k)
      ((pairChainEquiv ο ν n).symm a)
      ((pairChainEquiv ι μ n).symm b) =
    ((KrausChannel.tensorChain T n).tensor (KrausChannel.tensorChain S n)).kraus k a b := by
  induction n with
  | zero =>
    change (1 : ℂ) = 1 * 1
    rw [one_mul]
  | succ n ih =>
    rcases k with ⟨⟨k₀,k₁⟩, ⟨l₀,l₁⟩⟩
    rcases a with ⟨⟨a₀,a₁⟩, ⟨c₀,c₁⟩⟩
    rcases b with ⟨⟨b₀,b₁⟩, ⟨d₀,d₁⟩⟩
    simp only [pairChainEquiv_succ_symm_apply, KrausChannel.tensorChain,
      KrausChannel.tensor, Matrix.kroneckerMap, Matrix.of_apply]
    have hp := ih (k₀,l₀) (a₀,c₀) (b₀,d₀)
    simp only [KrausChannel.tensor, Matrix.kroneckerMap, Matrix.of_apply] at hp
    rw [hp]
    ring

/-- The exact equality of the interleaved and paired channel blocks after
reindexing their three finite coordinate systems. -/
theorem tensorChain_pair_reindex {ι μ ο ν κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype ο] [DecidableEq ο] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [Fintype η]
    (T : ℕ → KrausChannel ι ο κ) (S : ℕ → KrausChannel μ ν η) (n : ℕ) :
    (((KrausChannel.tensorChain (fun j => (T j).tensor (S j)) n).reindex
      (pairChainEquiv ι μ n) (pairChainEquiv ο ν n)).reindexKraus (pairChainEquiv κ η n)) =
      (KrausChannel.tensorChain T n).tensor (KrausChannel.tensorChain S n) := by
  apply KrausChannel.ext
  funext k
  ext a b
  exact tensorChain_paired_kraus T S n k a b

lemma reindex_output {ι μ ο ν κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype ο] [DecidableEq ο] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (T : KrausChannel ι ο κ) (ei : ι ≃ μ) (eo : ο ≃ ν) (ρ : DensityMatrix ι) :
    (T.reindex ei eo).output (ρ.reindex ei) = (T.output ρ).reindex eo := by
  apply DensityMatrix.ext
  exact T.reindex_map ei eo ρ.matrix

lemma reindexKraus_output {ι ο κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
    [Fintype κ] [Fintype η] (T : KrausChannel ι ο κ) (e : κ ≃ η)
    (ρ : DensityMatrix ι) : (T.reindexKraus e).output ρ = T.output ρ := by
  apply DensityMatrix.ext
  exact T.reindexKraus_map e ρ.matrix

/-- A tensor of local paired inputs, regrouped into the two input blocks,
produces precisely the regrouped tensor of the local paired outputs. -/
theorem pairedTensorChain_output {ι μ ο ν κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype ο] [DecidableEq ο] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [Fintype η]
    (T : ℕ → KrausChannel ι ο κ) (S : ℕ → KrausChannel μ ν η)
    (ρ : ℕ → DensityMatrix (ι × μ)) (n : ℕ) :
    ((KrausChannel.tensorChain T n).tensor (KrausChannel.tensorChain S n)).output
        ((DensityMatrix.tensorChain ρ n).reindex (pairChainEquiv ι μ n)) =
      (DensityMatrix.tensorChain (fun j => ((T j).tensor (S j)).output (ρ j)) n).reindex
        (pairChainEquiv ο ν n) := by
  rw [← tensorChain_pair_reindex T S n, reindexKraus_output, reindex_output,
    KrausChannel.tensorChain_output]

end Nonadditivity.BlockBell

end
end

section

/- Nonadditivity.ChannelExtensions -/
noncomputable section

namespace Nonadditivity.Channels

open Entropy
open scoped BigOperators ComplexOrder Matrix

variable {ι ο κ ζ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype ζ] [DecidableEq ζ]

theorem selector_complete :
    ∑ z : ζ, (selector (ι := ι) z).conjTranspose * selector z = 1 := by
  ext a b
  rcases a with ⟨z, i⟩
  rcases b with ⟨w, j⟩
  by_cases h : z = w <;> by_cases hij : i = j <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, selector, Matrix.conjTranspose_apply,
      Prod.mk.injEq, Matrix.one_apply, ite_and, h, hij]

/-- A fixed input control value, with its trace and positivity proved. -/
def labelledState (z : ζ) (ρ : DensityMatrix ι) : DensityMatrix (ζ × ι) where
  matrix := (selector z).conjTranspose * ρ.matrix * selector z
  positive := ρ.positive.conjTranspose_mul_mul_same _
  normalized := by
    rw [Matrix.trace_mul_cycle, selector_mul_adjoint]
    simp [ρ.normalized]

theorem select_labelledState (z w : ζ) (ρ : DensityMatrix ι) :
    selector z * (labelledState w ρ).matrix * (selector z).conjTranspose =
      if z = w then ρ.matrix else 0 := by
  change selector z * ((selector w).conjTranspose * ρ.matrix * selector w) *
    (selector z).conjTranspose = _
  have hmat : selector z * ((selector w).conjTranspose * ρ.matrix * selector w) *
      (selector z).conjTranspose =
      (selector z * (selector w).conjTranspose) * ρ.matrix *
      (selector w * (selector z).conjTranspose) := by simp only [Matrix.mul_assoc]
  rw [hmat]
  rw [selector_mul_adjoint, selector_mul_adjoint]
  by_cases h : z = w
  · subst w
    simp
  · simp [h, Ne.symm h]

namespace KrausChannel

/-- Measure the control, apply its selected channel, and discard the label. -/
def controlled (T : ζ → KrausChannel ι ο κ) : KrausChannel (ζ × ι) ο (ζ × κ) where
  kraus := fun zk => (T zk.1).kraus zk.2 * selector zk.1
  complete := by
    simp only [Matrix.conjTranspose_mul, Fintype.sum_prod_type]
    calc
      (∑ z, ∑ k, (selector z).conjTranspose * ((T z).kraus k).conjTranspose *
          ((T z).kraus k * selector z)) =
          ∑ z, (selector z).conjTranspose *
            (∑ k, ((T z).kraus k).conjTranspose * (T z).kraus k) * selector z := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [KrausChannel.complete, Matrix.mul_one]; exact selector_complete

omit [DecidableEq ο] in
theorem controlled_map (T : ζ → KrausChannel ι ο κ)
    (X : Matrix (ζ × ι) (ζ × ι) ℂ) :
    (controlled T).map X = ∑ z, (T z).map (selector z * X * (selector z).conjTranspose) := by
  simp only [map, controlled, Fintype.sum_prod_type, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

@[simp] theorem controlled_output_labelled (T : ζ → KrausChannel ι ο κ)
    (z : ζ) (ρ : DensityMatrix ι) :
    (controlled T).output (labelledState z ρ) = (T z).output ρ := by
  apply DensityMatrix.ext
  simp only [output_matrix, controlled_map, select_labelledState]
  simp only [apply_ite, map_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Conjugate every output of a channel by a fixed unitary. -/
def outputUnitary (T : KrausChannel ι ο κ) (U : unitary (Matrix ο ο ℂ)) :
    KrausChannel ι ο κ where
  kraus := fun k => (U : Matrix ο ο ℂ) * T.kraus k
  complete := by
    have hU : (U : Matrix ο ο ℂ).conjTranspose * (U : Matrix ο ο ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    calc
      (∑ k, ((U : Matrix ο ο ℂ) * T.kraus k).conjTranspose *
          ((U : Matrix ο ο ℂ) * T.kraus k)) =
          ∑ k, (T.kraus k).conjTranspose *
            ((U : Matrix ο ο ℂ).conjTranspose * (U : Matrix ο ο ℂ)) * T.kraus k := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [hU, Matrix.mul_one, T.complete]

theorem outputUnitary_map (T : KrausChannel ι ο κ) (U : unitary (Matrix ο ο ℂ))
    (X : Matrix ι ι ℂ) :
    (T.outputUnitary U).map X = (U : Matrix ο ο ℂ) * T.map X *
      (U : Matrix ο ο ℂ).conjTranspose := by
  simp only [map, outputUnitary, Matrix.conjTranspose_mul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.mul_assoc]

/-- The actual channel extension associated with a finite family of output unitaries. -/
def covariantExtension (T : KrausChannel ι ο κ)
    (U : ζ → unitary (Matrix ο ο ℂ)) : KrausChannel (ζ × ι) ο (ζ × κ) :=
  controlled (fun z => T.outputUnitary (U z))

end KrausChannel

end Nonadditivity.Channels

end
end

section

/- Nonadditivity.ConditionalStates -/
noncomputable section

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem positive_trace_real (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (A.trace.re : ℂ) = A.trace := by
  exact (Complex.eq_re_of_ofReal_le hA.trace_nonneg).symm

omit [DecidableEq ι] [Nonempty ι] in
theorem positive_trace_re_nonneg (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.trace_nonneg).1

/-- Conditional state of a positive matrix, with an arbitrary fixed state on
the zero-probability branch. -/
def normalizePositive (A : Matrix ι ι ℂ) (hA : A.PosSemidef) : DensityMatrix ι :=
  if h : A.trace.re = 0 then maximallyMixed ι else
    { matrix := (((A.trace.re)⁻¹ : ℝ) : ℂ) • A
      positive := hA.smul (by exact_mod_cast inv_nonneg.mpr (positive_trace_re_nonneg A hA))
      normalized := by
        rw [Matrix.trace_smul, smul_eq_mul, ← positive_trace_real A hA]
        simp only [Complex.ofReal_re, ← Complex.ofReal_mul, inv_mul_cancel₀ h,
          Complex.ofReal_one] }

/-- Renormalization exactly recovers the original positive matrix, including
the zero-trace case. -/
theorem trace_smul_normalizePositive (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    (A.trace.re : ℂ) • (normalizePositive A hA).matrix = A := by
  by_cases h : A.trace.re = 0
  · have hz : A.trace = 0 := by rw [← positive_trace_real A hA, h]; simp
    have hzero := hA.trace_eq_zero_iff.mp hz
    simp [hzero]
  · simp only [normalizePositive, dif_neg h, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]

end Nonadditivity.Entropy

end
end

section

/- Nonadditivity.Weyl -/
noncomputable section

namespace Nonadditivity.Weyl

open scoped BigOperators ComplexConjugate

variable {d : ℕ} [NeZero d]

def phase (t : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal (fun i => ZMod.stdAddChar (t * i))

def shift (s : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  (Equiv.addRight s).permMatrix ℂ

theorem char_star (a : ZMod d) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  simp only [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

theorem char_mul_star (a : ZMod d) :
    ZMod.stdAddChar a * star (ZMod.stdAddChar a) = 1 := by
  rw [char_star, ← AddChar.map_add_eq_mul]
  simp

theorem phase_unitary (t : ZMod d) : phase t ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose]
  simp only [phase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    exact char_mul_star _
  · simp [hij]

theorem shift_unitary (s : ZMod d) : shift s ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  simp only [shift, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

def unitaryMatrix (s t : ZMod d) : Matrix.unitaryGroup (ZMod d) ℂ :=
  ⟨phase t * shift s, (Matrix.unitaryGroup (ZMod d) ℂ).mul_mem
    (phase_unitary t) (shift_unitary s)⟩

theorem shifted_conjugation_apply (s : ZMod d)
    (A : Matrix (ZMod d) (ZMod d) ℂ) (i j : ZMod d) :
    (shift s * A * (shift s).conjTranspose) i j = A (i + s) (j + s) := by
  simp only [shift, Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
    Matrix.submatrix_apply, Equiv.Perm.inv_def, Equiv.symm_symm, id_eq]
  rfl

theorem conjugation_apply (s t : ZMod d)
    (A : Matrix (ZMod d) (ZMod d) ℂ) (i j : ZMod d) :
    ((unitaryMatrix s t : Matrix (ZMod d) (ZMod d) ℂ) * A *
      (unitaryMatrix s t : Matrix (ZMod d) (ZMod d) ℂ).conjTranspose) i j =
    ZMod.stdAddChar (t * (i - j)) * A (i + s) (j + s) := by
  change ((phase t * shift s) * A * (phase t * shift s).conjTranspose) i j = _
  rw [Matrix.conjTranspose_mul]
  have hmat : (phase t * shift s) * A * ((shift s).conjTranspose * (phase t).conjTranspose) =
      phase t * (shift s * A * (shift s).conjTranspose) * (phase t).conjTranspose := by
    simp only [Matrix.mul_assoc]
  rw [hmat]
  simp only [phase, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_conjTranspose, Pi.star_apply, shifted_conjugation_apply]
  rw [char_star]
  have he : t * (i - j) = t * i + -(t * j) := by ring
  rw [he, AddChar.map_add_eq_mul]
  ring

theorem character_orthogonality (a : ZMod d) :
    (∑ t : ZMod d, ZMod.stdAddChar (t * a)) = if a = 0 then (d : ℂ) else 0 := by
  simpa [ZMod.card] using
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar d)

def twirlSum (A : Matrix (ZMod d) (ZMod d) ℂ) : Matrix (ZMod d) (ZMod d) ℂ :=
  ∑ s : ZMod d, ∑ t : ZMod d,
    (unitaryMatrix s t : Matrix (ZMod d) (ZMod d) ℂ) * A *
      (unitaryMatrix s t : Matrix (ZMod d) (ZMod d) ℂ).conjTranspose

/-- Exact unnormalized Weyl twirl for every complex matrix. -/
theorem twirl_sum_eq (A : Matrix (ZMod d) (ZMod d) ℂ) :
    twirlSum A = Matrix.diagonal (fun _ => (d : ℂ) * Matrix.trace A) := by
  ext i j
  simp only [twirlSum, Matrix.sum_apply, conjugation_apply, ← Finset.sum_mul,
    character_orthogonality]
  by_cases hij : i = j
  · subst j
    simp only [sub_self, if_pos]
    rw [← Finset.mul_sum]
    have htrace : (∑ s : ZMod d, A (i + s) (i + s)) = Matrix.trace A := by
      exact Fintype.sum_bijective _ (AddGroup.addLeft_bijective i) _ _ (fun _ => rfl)
    rw [htrace]
    simp
  · simp [sub_ne_zero.mpr hij, hij]

def uniformAverage (A : Matrix (ZMod d) (ZMod d) ℂ) : Matrix (ZMod d) (ZMod d) ℂ :=
  (1 / ((d : ℂ) * d)) • twirlSum A

/-- The normalized twirl is the completely depolarizing map. -/
theorem uniform_average_eq (A : Matrix (ZMod d) (ZMod d) ℂ) :
    uniformAverage A = (Matrix.trace A / (d : ℂ)) • (1 : Matrix (ZMod d) (ZMod d) ℂ) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  ext i j
  rw [uniformAverage, twirl_sum_eq]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
    field_simp
  · simp [Matrix.smul_apply, hij]

def family (q : ZMod d × ZMod d) : Matrix.unitaryGroup (ZMod d) ℂ :=
  unitaryMatrix q.1 q.2

theorem uniform_average_eq_family_sum (A : Matrix (ZMod d) (ZMod d) ℂ) :
    uniformAverage A = ∑ q : ZMod d × ZMod d,
      (1 / ((d : ℂ) * d)) •
        ((family q : Matrix (ZMod d) (ZMod d) ℂ) * A *
          (family q : Matrix (ZMod d) (ZMod d) ℂ).conjTranspose) := by
  simp only [uniformAverage, twirlSum, family, Fintype.sum_prod_type, Finset.smul_sum]

def uniformWeight (_ : ZMod d × ZMod d) : ℝ := 1 / ((d : ℝ) * d)

omit [NeZero d] in
theorem uniformWeight_nonneg (q : ZMod d × ZMod d) : 0 ≤ uniformWeight q := by
  dsimp [uniformWeight]
  positivity

theorem uniformWeight_sum : (∑ q : ZMod d × ZMod d, uniformWeight q) = 1 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul, Nat.cast_mul]
  field_simp

omit [NeZero d] in
theorem uniformWeight_complex (q : ZMod d × ZMod d) :
    (uniformWeight q : ℂ) = 1 / ((d : ℂ) * d) := by
  simp [uniformWeight]

theorem uniform_average_eq_weighted_sum (A : Matrix (ZMod d) (ZMod d) ℂ) :
    uniformAverage A = ∑ q : ZMod d × ZMod d,
      (uniformWeight q : ℂ) •
        ((family q : Matrix (ZMod d) (ZMod d) ℂ) * A *
          (family q : Matrix (ZMod d) (ZMod d) ℂ).conjTranspose) := by
  simp only [uniformWeight_complex, uniform_average_eq_family_sum]

/-- The completely depolarizing channel as an actual normalized Kraus family
of `d²` explicit unitaries. -/
def depolarizingChannel :
    Channels.KrausChannel (ZMod d) (ZMod d) (ZMod d × ZMod d) :=
  Channels.KrausChannel.randomUnitary uniformWeight uniformWeight_nonneg uniformWeight_sum family

theorem depolarizingChannel_map (A : Matrix (ZMod d) (ZMod d) ℂ) :
    (depolarizingChannel (d := d)).map A =
      (Matrix.trace A / (d : ℂ)) • (1 : Matrix (ZMod d) (ZMod d) ℂ) := by
  rw [depolarizingChannel, Channels.KrausChannel.randomUnitary_map,
    ← uniform_average_eq_weighted_sum, uniform_average_eq]

end Nonadditivity.Weyl

end
end

section

/- Nonadditivity.ChannelEntropy -/
noncomputable section

namespace Nonadditivity.Channels

open Entropy
open scoped BigOperators ComplexOrder Matrix

variable {ι ο κ ζ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype ζ] [DecidableEq ζ]

def inputBlock (ρ : DensityMatrix (ζ × ι)) (z : ζ) : Matrix ι ι ℂ :=
  selector z * ρ.matrix * (selector z).conjTranspose

theorem inputBlock_positive (ρ : DensityMatrix (ζ × ι)) (z : ζ) :
    (inputBlock ρ z).PosSemidef := ρ.positive.mul_mul_conjTranspose_same _

def inputWeight (ρ : DensityMatrix (ζ × ι)) (z : ζ) : ℝ := (inputBlock ρ z).trace.re

theorem inputWeight_nonneg (ρ : DensityMatrix (ζ × ι)) (z : ζ) : 0 ≤ inputWeight ρ z :=
  positive_trace_re_nonneg _ (inputBlock_positive ρ z)

theorem inputWeight_sum (ρ : DensityMatrix (ζ × ι)) : ∑ z, inputWeight ρ z = 1 := by
  have ht : ∑ z, (inputBlock ρ z).trace = 1 := by
    calc
      (∑ z, (inputBlock ρ z).trace) =
          ∑ z, (ρ.matrix * ((selector z).conjTranspose * selector z)).trace := by
        apply Finset.sum_congr rfl
        intro z _
        unfold inputBlock
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (ρ.matrix * (∑ z, (selector z).conjTranspose * selector z)).trace := by
        rw [Matrix.mul_sum, Matrix.trace_sum]
      _ = 1 := by rw [selector_complete, Matrix.mul_one, ρ.normalized]
  have h := congrArg Complex.re ht
  simpa [inputWeight] using h

def conditionalInput [Nonempty ι] (ρ : DensityMatrix (ζ × ι)) (z : ζ) : DensityMatrix ι :=
  normalizePositive (inputBlock ρ z) (inputBlock_positive ρ z)

theorem inputWeight_smul_conditionalInput [Nonempty ι]
    (ρ : DensityMatrix (ζ × ι)) (z : ζ) :
    (inputWeight ρ z : ℂ) • (conditionalInput ρ z).matrix = inputBlock ρ z :=
  trace_smul_normalizePositive _ _

namespace KrausChannel

/-- Every controlled-channel output is the explicitly normalized mixture of
its branch outputs, including branches of probability zero. -/
theorem controlled_output_mixture [Nonempty ι]
    (T : ζ → KrausChannel ι ο κ) (ρ : DensityMatrix (ζ × ι)) :
    (controlled T).output ρ = DensityMatrix.mixture (inputWeight ρ)
      (inputWeight_nonneg ρ) (inputWeight_sum ρ)
      (fun z => (T z).output (conditionalInput ρ z)) := by
  apply DensityMatrix.ext
  simp only [output_matrix, DensityMatrix.mixture_matrix, controlled_map]
  apply Finset.sum_congr rfl
  intro z _
  rw [← map_smul, inputWeight_smul_conditionalInput]
  rfl

theorem outputUnitary_output (T : KrausChannel ι ο κ)
    (U : unitary (Matrix ο ο ℂ)) (ρ : DensityMatrix ι) :
    (T.outputUnitary U).output ρ = (T.output ρ).unitaryConjugate U := by
  apply DensityMatrix.ext
  exact T.outputUnitary_map U ρ.matrix

end KrausChannel
end Nonadditivity.Channels

end
end

section

/- Nonadditivity.BlockConstruction -/
noncomputable section

namespace Nonadditivity

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

namespace Entropy

/-- Every finite tensor block of a nonempty index type is nonempty. -/
instance tensorChainIndexNonempty (ι : Type*) [Nonempty ι] :
    (n : ℕ) → Nonempty (TensorChainIndex ι n)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | n + 1 => by
    change Nonempty (TensorChainIndex ι n × ι)
    letI := tensorChainIndexNonempty ι n
    infer_instance

end Entropy

namespace Channels.KrausChannel

open Entropy

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

omit [DecidableEq ο] in
/-- Relabeling the two tensor factors is relabeling by the product equivalence. -/
theorem reindex_tensor_eq [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]
    {ι' ο' μ' ν' : Type*}
    [Fintype ι'] [DecidableEq ι'] [Fintype ο']
    [Fintype μ'] [DecidableEq μ'] [Fintype ν']
    (T : Channels.KrausChannel ι ο κ) (S : Channels.KrausChannel μ ν η)
    (ei : ι ≃ ι') (eo : ο ≃ ο') (em : μ ≃ μ') (en : ν ≃ ν') :
    (T.reindex ei eo).tensor (S.reindex em en) =
      (T.tensor S).reindex (ei.prodCongr em) (eo.prodCongr en) := by
  apply ext
  funext k
  ext a b
  rfl

/-- Relabel the actual output state together with the actual channel. -/
theorem reindex_output_eq [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]
    (T : Channels.KrausChannel ι ο κ) (ei : ι ≃ μ) (eo : ο ≃ ν) (ρ : DensityMatrix ι) :
    (T.reindex ei eo).output (ρ.reindex ei) = (T.output ρ).reindex eo := by
  apply DensityMatrix.ext
  exact T.reindex_map ei eo ρ.matrix

end Channels.KrausChannel

namespace BlockConstruction

open Entropy Channels Channels.KrausChannel
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : ℕ} [NeZero K]

end BlockConstruction
end Nonadditivity

end
end

section

/- Nonadditivity.FreeBridge -/
noncomputable section

namespace Nonadditivity.FreeBridge

open Nonadditivity.Entropy Nonadditivity.AdjointPurity
open scoped BigOperators Matrix

universe u

/-- The canonical ordered tuple associated with a recursively nested tensor label.
The last local tensor coordinate is the last coordinate of the finite tuple. -/
def chainTupleEquiv (α : Type u) : (n : ℕ) → TensorChainIndex α n ≃ (Fin n → α)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by funext i; exact Fin.elim0 i }
  | n + 1 =>
    { toFun := fun x => Fin.snoc (chainTupleEquiv α n x.1) x.2
      invFun := fun x => ((chainTupleEquiv α n).symm (Fin.init x), x (Fin.last n))
      left_inv := fun x => by rcases x with ⟨a,b⟩; simp <;> rfl
      right_inv := fun x => by simp [Fin.snoc_init_self] }

section Reindex

variable {ι ο : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο]

omit [DecidableEq ι] [DecidableEq ο] in
/-- Trace is preserved by a bijective change of matrix basis labels. -/
theorem trace_submatrix_equiv (e : ι ≃ ο) (A : Matrix ο ο ℂ) :
    (A.submatrix e e).trace = A.trace := by
  exact e.sum_comp (fun i => A i i)

end Reindex

section Comparison

variable {K n : ℕ} {ο : Type*} [Fintype ο] [DecidableEq ο]

end Comparison

section Block

variable {K n : ℕ} [NeZero K]

end Block

end Nonadditivity.FreeBridge

end
end

section

/- Nonadditivity.HaarMomentTail -/
noncomputable section

namespace Nonadditivity.HaarMomentTail

open Filter
open scoped Matrix Matrix.Norms.L2Operator Topology ENNReal

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace of any power, computed using the actual Hermitian spectral theorem. -/
theorem trace_pow_re_eq_sum (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (q : ℕ) :
    (A ^ q).trace.re = ∑ i, hA.eigenvalues i ^ q := by
  let U := hA.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hs : A = Unitary.conjStarAlgAut ℂ _ U D := hA.spectral_theorem
  have ht : (A ^ q).trace = (D ^ q).trace := by
    rw [hs, ← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [ht]
  simp [D, Matrix.diagonal_pow, Matrix.trace_diagonal, ← Complex.ofReal_pow]

/-- An even trace moment dominates the corresponding power of the actual
operator norm, without a dimension factor for the unnormalized trace. -/
theorem norm_pow_le_trace_even [Nonempty ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (p : ℕ) :
    ‖A‖ ^ (2 * p) ≤ (A ^ (2 * p)).trace.re := by
  classical
  letI : CStarAlgebra (Matrix ι ι ℂ) := { }
  let f : ι → ℂ := fun i => (hA.eigenvalues i : ℂ)
  have hn : ‖A‖ = ‖f‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [StarAlgEquiv.norm_map, Matrix.l2_opNorm_diagonal]
    rfl
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖f i‖)
    Finset.univ_nonempty
  have hm : ‖f‖ = ‖f i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _)))
    (norm_le_pi_norm f i)
  rw [hn, hm, trace_pow_re_eq_sum A hA]
  have he : ‖f i‖ ^ (2 * p) = hA.eigenvalues i ^ (2 * p) := by
    simp only [f, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs]
  rw [he]
  exact Finset.single_le_sum (f := fun j => hA.eigenvalues j ^ (2 * p))
    (fun j _ => by rw [pow_mul]; positivity) (Finset.mem_univ i)

end Nonadditivity.HaarMomentTail

end
end

section

/- Nonadditivity.HolevoTensorSuperadditivity -/
noncomputable section

namespace Nonadditivity

open Entropy Channels Channels.KrausChannel
open scoped BigOperators Kronecker Matrix

namespace StateEnsembles

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

end StateEnsembles

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]

@[simp] theorem holevoBits_reindex
    [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (ei : ι ≃ μ) (eo : ο ≃ ν) :
    (T.reindex ei eo).holevoBits = T.holevoBits := by rw [holevoBits, holevo_reindex]; rfl

theorem holevoBits_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevoBits = S.holevoBits := by
  rw [holevoBits, T.holevo_eq_of_map_eq S h]; rfl

end Channels.KrausChannel
end Nonadditivity

end
end

section

/- Nonadditivity.HolevoRateLimit -/
noncomputable section

namespace Nonadditivity.RegularizedHolevo

open Entropy Channels Channels.KrausChannel ActualConsequences
open Filter Topology
open scoped Kronecker Matrix

universe u

/-- Split a positive tensor chain into two positive blocks. -/
def positiveTensorSplit (ι : Type u) (m : ℕ) : (n : ℕ) →
    PositiveTensorIndex ι (m + n + 1) ≃
      PositiveTensorIndex ι m × PositiveTensorIndex ι n
  | 0 => Equiv.refl _
  | n + 1 => ((positiveTensorSplit ι m n).prodCongr (Equiv.refl ι)).trans
      (Equiv.prodAssoc _ _ _)

variable {ι ο κ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

/-- The concrete Kraus coefficients regroup under the tensor split. -/
theorem positiveTensorSplit_kraus (T : KrausChannel ι ο κ) (m n : ℕ)
    (k : PositiveTensorIndex κ (m + n + 1))
    (a : PositiveTensorIndex ο (m + n + 1))
    (b : PositiveTensorIndex ι (m + n + 1)) :
    (positiveTensorPower T (m + n + 1)).kraus k a b =
      ((positiveTensorPower T m).tensor (positiveTensorPower T n)).kraus
        (positiveTensorSplit κ m n k) (positiveTensorSplit ο m n a)
        (positiveTensorSplit ι m n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (positiveTensorPower T (m + n + 1)).kraus k.1 a.1 b.1 *
      T.kraus k.2 a.2 b.2 = _
    rw [ih]
    simp only [tensor, Matrix.kroneckerMap_apply, positiveTensorSplit,
      positiveTensorPower]
    exact mul_assoc _ _ _

/-- Regrouping tensor powers is equality of actual Kraus channels after basis
and environment relabeling. -/
theorem positiveTensorPower_split (T : KrausChannel ι ο κ) (m n : ℕ) :
    (((positiveTensorPower T (m + n + 1)).reindex
      (positiveTensorSplit ι m n) (positiveTensorSplit ο m n)).reindexKraus
        (positiveTensorSplit κ m n)) =
      (positiveTensorPower T m).tensor (positiveTensorPower T n) := by
  apply KrausChannel.ext
  funext k
  ext a b
  have h := positiveTensorSplit_kraus T m n
    ((positiveTensorSplit κ m n).symm k)
    ((positiveTensorSplit ο m n).symm a)
    ((positiveTensorSplit ι m n).symm b)
  simpa only [Equiv.apply_symm_apply] using! h

end Nonadditivity.RegularizedHolevo

namespace Nonadditivity.ActualConsequences.FiniteQuantumChannel

open Nonadditivity.RegularizedHolevo
open Filter Topology

end Nonadditivity.ActualConsequences.FiniteQuantumChannel

end
end


