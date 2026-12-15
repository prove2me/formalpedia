-- Prove2me | Definitions.hex_ab.hex_3d.Def_NCOperators
-- name    : NCOperators
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:03:52.790038+00:00
-- url     : https://prove2.me/theorems/ab3d4675-e9db-5353-a307-e14f2130b771
-- title:
--   Controlled channels, Bell vectors and covariant extensions
-- statement:
--   A channel controlled by a classical label acts by applying the chosen output unitary on each diagonal block. Its output entropy is bounded below by the average conditional output entropy. The Bell vector identities express the effect of conjugating the unitary acting on the second register.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, Sections II and VIII. Supporting Nonadditivity modules ChannelExtensions, ChannelEntropy and BellOutput.

import Definitions.hex_9f.hex_2f.Def_NCAnalytic
import Definitions.hex_7b.hex_cc.Def_QPCEntropy

/- Nonadditivity.ChannelExtensions -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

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

/- Nonadditivity.ChannelEntropy -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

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

/-- A uniform lower output entropy bound survives measuring and discarding
the branch register. -/
theorem controlled_output_entropy_lower [Nonempty ι]
    (T : ζ → KrausChannel ι ο κ) {s : ℝ}
    (hentropy : ∀ z (ρ : DensityMatrix ι), s ≤ ((T z).output ρ).vonNeumann)
    (ρ : DensityMatrix (ζ × ι)) : s ≤ ((controlled T).output ρ).vonNeumann := by
  rw [controlled_output_mixture]
  have hconc := EntropyMixtures.densityMatrix_mixture_entropy_concave
    (inputWeight ρ) (inputWeight_nonneg ρ) (inputWeight_sum ρ)
    (fun z => (T z).output (conditionalInput ρ z))
  have hsum : s ≤ ∑ z, inputWeight ρ z * ((T z).output (conditionalInput ρ z)).vonNeumann := by
    calc
      s = ∑ z, inputWeight ρ z * s := by rw [← Finset.sum_mul, inputWeight_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun z _ =>
        mul_le_mul_of_nonneg_left (hentropy z _) (inputWeight_nonneg ρ z))
  exact hsum.trans hconc

theorem outputUnitary_output (T : KrausChannel ι ο κ)
    (U : unitary (Matrix ο ο ℂ)) (ρ : DensityMatrix ι) :
    (T.outputUnitary U).output ρ = (T.output ρ).unitaryConjugate U := by
  apply DensityMatrix.ext
  exact T.outputUnitary_map U ρ.matrix

theorem outputUnitary_entropy (T : KrausChannel ι ο κ)
    (U : unitary (Matrix ο ο ℂ)) (ρ : DensityMatrix ι) :
    ((T.outputUnitary U).output ρ).vonNeumann = (T.output ρ).vonNeumann := by
  rw [outputUnitary_output, DensityMatrix.unitaryConjugate_entropy]

theorem covariantExtension_entropy_lower [Nonempty ι]
    (T : KrausChannel ι ο κ) (U : ζ → unitary (Matrix ο ο ℂ)) {s : ℝ}
    (hentropy : ∀ ρ : DensityMatrix ι, s ≤ (T.output ρ).vonNeumann)
    (ρ : DensityMatrix (ζ × ι)) :
    s ≤ ((T.covariantExtension U).output ρ).vonNeumann := by
  apply controlled_output_entropy_lower
  intro z σ
  rw [outputUnitary_entropy]
  exact hentropy σ
end KrausChannel
end Nonadditivity.Channels
end
end

/- Nonadditivity.BellOutput -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/

noncomputable section

namespace Nonadditivity.BellOutput

open Nonadditivity.Entropy
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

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

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem star_mulVec {κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    star (A *ᵥ v) = star v ᵥ* A.conjTranspose := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    mul_comm]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- Conjugation transports the rank-one matrix of a vector. -/
theorem conjugation_vecMulVec {κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    A * Matrix.vecMulVec v (star v) * A.conjTranspose =
      Matrix.vecMulVec (A *ᵥ v) (star (A *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]
end Nonadditivity.BellOutput
end
end


