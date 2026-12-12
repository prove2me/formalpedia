-- Prove2me | Definitions.hex_ca.hex_a2.Def_ECBase02
-- name    : ECBase02
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:15:21.913666+00:00
-- url     : https://prove2.me/theorems/caa2a664-6337-5ee3-93f0-ca326e1f3d62
-- title:
--   Regularized Holevo information
-- statement:
--   For a finite quantum channel $T$ with output dimension $d$, let $\chi(T)$ be its Holevo quantity in bits. Define
--   $$
--   C(T)=\sup_{m\ge1}\frac{\chi(T^{\otimes m})}{m}.
--   $$
--   Each term is at most $\log_2 d$, so the supremum is finite. The tensor powers are built from the Kraus operators of $T$. The supremum defining each Holevo quantity allows input states entangled across the $m$ uses. Relabeling the input and output bases preserves the Holevo quantity.
-- source:
--   Jinzhao Wang, Classical capacity of quantum channels is extensively superadditive, Lean sources at https://github.com/JWang226/Holevo-Additivity-Gap/tree/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity. Adapted for Lean 4.33.1 from Scalar, AdjointPurity, ChannelExtensions, ChannelReindex, QuantumHolevo, HolevoBits, ActualConsequences, RegularizedHolevo, TensorPowers, HolevoTensorSuperadditivity.

import Definitions.hex_f6.hex_cc.Def_ECBase01
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Reindex

section

/- Nonadditivity.Scalar -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/
noncomputable section

namespace Nonadditivity.Scalar

def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
end Nonadditivity.Scalar
end
end

section

/- Nonadditivity.AdjointPurity -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/
noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Even though a product of positive matrices need not be positive,
its trace is nonnegative. -/
theorem trace_mul_nonneg {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hQ : (CFC.sqrt A).conjTranspose = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have htrace := (hB.conjTranspose_mul_mul_same (CFC.sqrt A)).trace_nonneg
  rw [Matrix.trace_mul_cycle, hQ, CFC.sqrt_mul_sqrt_self A hA.nonneg] at htrace
  exact htrace

/-- A normalized density matrix evaluates every Hermitian observable below
its operator norm. This supplies the missing input-state estimate. -/
theorem state_expectation_re_le_opNorm (ρ : DensityMatrix ι)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (ρ.matrix * A).trace.re ≤ ‖A‖ := by
  let _ : CStarAlgebra (Matrix ι ι ℂ) := { }
  have hupper : A ≤ algebraMap ℝ (Matrix ι ι ℂ) ‖A‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (A := Matrix ι ι ℂ) hA.isSelfAdjoint
  have htrace := trace_mul_nonneg ρ.positive (Matrix.le_iff.mp hupper)
  have hscalar : (ρ.matrix * algebraMap ℝ (Matrix ι ι ℂ) ‖A‖).trace = (‖A‖ : ℂ) := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, ρ.normalized]
  have hre : 0 ≤ (ρ.matrix * (algebraMap ℝ (Matrix ι ι ℂ) ‖A‖ - A)).trace.re :=
    (RCLike.nonneg_iff.mp htrace).1
  rw [Matrix.mul_sub, Matrix.trace_sub, hscalar, Complex.sub_re, Complex.ofReal_re] at hre
  linarith
end Nonadditivity.AdjointPurity
end
end

section

/- Nonadditivity.ChannelExtensions -/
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

/-- Select a classical block of the input matrix. -/
def selector (z : ζ) : Matrix ι (ζ × ι) ℂ :=
  Matrix.of fun i w => if w = (z, i) then 1 else 0

theorem selector_mul_adjoint (z w : ζ) :
    selector (ι := ι) z * (selector (ι := ι) w).conjTranspose =
      if z = w then 1 else 0 := by
  ext i j
  by_cases h : z = w <;> by_cases hij : i = j <;>
    simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply,
      Prod.mk.injEq, Matrix.one_apply,
      h, hij, eq_comm]
end Nonadditivity.Channels
end
end

section

/- Nonadditivity.ChannelReindex -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Channel reindexing and environment-coordinate identities

These are actual finite matrix identities. In particular, complementing a tensor
product and conjugating a complement commute without an assumed entropy law.
-/

noncomputable section

namespace Nonadditivity

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

namespace Entropy

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

/-- Relabel an actual density matrix by a basis equivalence. -/
def DensityMatrix.reindex (ρ : DensityMatrix ι) (e : ι ≃ μ) : DensityMatrix μ where
  matrix := Matrix.reindex e e ρ.matrix
  positive := ρ.positive.submatrix e.symm
  normalized := by
    change (∑ j, ρ.matrix (e.symm j) (e.symm j)) = 1
    exact (e.symm.sum_comp (fun i => ρ.matrix i i)).trans ρ.normalized

/-- Relabeling preserves the actual von Neumann entropy, via characteristic roots. -/
theorem DensityMatrix.reindex_entropy (ρ : DensityMatrix ι) (e : ι ≃ μ) :
    (ρ.reindex e).vonNeumann = ρ.vonNeumann := by
  have hc : (ρ.reindex e).matrix.charpoly = ρ.matrix.charpoly :=
    Matrix.charpoly_reindex e ρ.matrix
  have he := (ρ.reindex e).positive.isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc, ρ.positive.isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hs := congrArg (fun s : Multiset ℂ =>
    (s.map (fun z => z.re * Real.log z.re)).sum) he
  simp only [Multiset.map_map, Function.comp_def] at hs
  change (∑ i, ρ.weights i * Real.log (ρ.weights i)) =
    ∑ i, (ρ.reindex e).weights i * Real.log ((ρ.reindex e).weights i) at hs
  exact congrArg Neg.neg hs.symm

end Entropy

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]

/-- The complement and complex conjugation have identical Kraus tensors. -/
theorem complementary_conjugate_map (T : Channels.KrausChannel ι ο κ)
    (X : Matrix ι ι ℂ) :
    T.conjugate.complementary.map X = T.complementary.conjugate.map X := rfl

/-- The complement of a tensor product equals the tensor of the complements. -/
theorem complementary_tensor_map [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]
    (T : Channels.KrausChannel ι ο κ) (S : Channels.KrausChannel μ ν η)
    (X : Matrix (ι × μ) (ι × μ) ℂ) :
    (T.tensor S).complementary.map X = (T.complementary.tensor S.complementary).map X := rfl

/-- Relabel the input and output basis indices of an actual Kraus channel. -/
def reindex [Fintype μ] [DecidableEq μ] [Fintype ν]
    (T : Channels.KrausChannel ι ο κ) (ei : ι ≃ μ) (eo : ο ≃ ν) :
    Channels.KrausChannel μ ν κ where
  kraus := fun k => (T.kraus k).submatrix eo.symm ei.symm
  complete := by
    simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    calc
      (∑ k, ((T.kraus k).conjTranspose * T.kraus k).submatrix ei.symm ei.symm) =
          (∑ k, (T.kraus k).conjTranspose * T.kraus k).submatrix ei.symm ei.symm := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.submatrix_apply]
      _ = 1 := by rw [T.complete]; exact Matrix.submatrix_one_equiv ei.symm

/-- The channel's reindexing is the concrete conjugation of its input/output coordinates. -/
theorem reindex_map [Fintype μ] [DecidableEq μ] [Fintype ν]
    (T : Channels.KrausChannel ι ο κ) (ei : ι ≃ μ) (eo : ο ≃ ν)
    (X : Matrix ι ι ℂ) :
    (T.reindex ei eo).map (Matrix.reindex ei ei X) = Matrix.reindex eo eo (T.map X) := by
  simp only [map, reindex, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  ext a b
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]

/-- Kraus-index equivalences do not change the actual channel map. -/
theorem map_eq_of_kraus_equiv [Fintype η]
    (T : Channels.KrausChannel ι ο κ) (S : Channels.KrausChannel ι ο η)
    (e : κ ≃ η) (h : ∀ l, S.kraus l = T.kraus (e.symm l)) (X : Matrix ι ι ℂ) :
    S.map X = T.map X := by
  simp only [map, h]
  exact e.symm.sum_comp (fun k => T.kraus k * X * (T.kraus k).conjTranspose)

/-- Relabel the environment index; the represented channel is unchanged. -/
def reindexKraus [Fintype η] (T : Channels.KrausChannel ι ο κ) (e : κ ≃ η) :
    Channels.KrausChannel ι ο η where
  kraus := fun l => T.kraus (e.symm l)
  complete := (e.symm.sum_comp (fun k => (T.kraus k).conjTranspose * T.kraus k)).trans T.complete

@[simp] theorem reindexKraus_map [Fintype η] (T : Channels.KrausChannel ι ο κ)
    (e : κ ≃ η) (X : Matrix ι ι ℂ) : (T.reindexKraus e).map X = T.map X :=
  map_eq_of_kraus_equiv T _ e (fun _ => rfl) X

section FourFactorShuffle

variable {i₁ i₂ i₃ i₄ o₁ o₂ o₃ o₄ k₁ k₂ k₃ k₄ : Type*}
variable [Fintype i₁] [DecidableEq i₁] [Fintype i₂] [DecidableEq i₂]
variable [Fintype i₃] [DecidableEq i₃] [Fintype i₄] [DecidableEq i₄]
variable [Fintype o₁] [Fintype o₂] [Fintype o₃] [Fintype o₄]
variable [Fintype k₁] [Fintype k₂] [Fintype k₃] [Fintype k₄]

/-- Regroup four actual channel factors, with the input and output basis
permutations explicit. This applies to arbitrary entangled inputs. -/
theorem tensor_shuffle_map
    (T₁ : Channels.KrausChannel i₁ o₁ k₁) (T₂ : Channels.KrausChannel i₂ o₂ k₂)
    (T₃ : Channels.KrausChannel i₃ o₃ k₃) (T₄ : Channels.KrausChannel i₄ o₄ k₄)
    (X : Matrix ((i₁ × i₂) × (i₃ × i₄)) ((i₁ × i₂) × (i₃ × i₄)) ℂ) :
    ((T₁.tensor T₃).tensor (T₂.tensor T₄)).map
      (Matrix.reindex (Equiv.prodProdProdComm i₁ i₂ i₃ i₄)
        (Equiv.prodProdProdComm i₁ i₂ i₃ i₄) X) =
      Matrix.reindex (Equiv.prodProdProdComm o₁ o₂ o₃ o₄)
        (Equiv.prodProdProdComm o₁ o₂ o₃ o₄)
        (((T₁.tensor T₂).tensor (T₃.tensor T₄)).map X) := by
  rw [← reindex_map ((T₁.tensor T₂).tensor (T₃.tensor T₄))
    (Equiv.prodProdProdComm i₁ i₂ i₃ i₄) (Equiv.prodProdProdComm o₁ o₂ o₃ o₄) X]
  apply map_eq_of_kraus_equiv _ _ (Equiv.prodProdProdComm k₁ k₂ k₃ k₄)
  intro k
  ext a b
  simp [reindex, tensor, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Equiv.prodProdProdComm]
  ring

end FourFactorShuffle

end Channels.KrausChannel
end Nonadditivity
end
end

section

/- Nonadditivity.QuantumHolevo -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/
noncomputable section

namespace Nonadditivity.Channels.KrausChannel

open Nonadditivity Entropy AdjointPurity
open scoped Matrix.Norms.L2Operator

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]

def outputs (T : KrausChannel ι ο κ) : Set (DensityMatrix ο) := Set.range T.output

def minimumEntropy (T : KrausChannel ι ο κ) : ℝ :=
  StateEnsembles.minimumEntropy T.outputs

def holevo (T : KrausChannel ι ο κ) : ℝ := StateEnsembles.quantity T.outputs

theorem outputs_nonempty [Nonempty ι] (T : KrausChannel ι ο κ) : T.outputs.Nonempty :=
  ⟨T.output (maximallyMixed ι), maximallyMixed ι, rfl⟩

theorem holevo_nonneg [Nonempty ι] [Nonempty ο] (T : KrausChannel ι ο κ) :
    0 ≤ T.holevo := StateEnsembles.quantity_nonneg T.outputs_nonempty

theorem holevo_le_of_output_entropy [Nonempty ι] [Nonempty ο]
    (T : KrausChannel ι ο κ) {s : ℝ}
    (hentropy : ∀ ρ : DensityMatrix ι, s ≤ (T.output ρ).vonNeumann) :
    T.holevo ≤ Real.log (Fintype.card ο) - s := by
  apply StateEnsembles.quantity_le T.outputs_nonempty
  rintro _ ⟨ρ, rfl⟩
  exact hentropy ρ

theorem holevo_le_log_dim_sub_minimumEntropy [Nonempty ι] [Nonempty ο]
    (T : KrausChannel ι ο κ) :
    T.holevo ≤ Real.log (Fintype.card ο) - T.minimumEntropy :=
  StateEnsembles.quantity_le_log_dim_sub_minimumEntropy T.outputs_nonempty
end Nonadditivity.Channels.KrausChannel
end
end

section

/- Nonadditivity.HolevoBits -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/
noncomputable section

namespace Nonadditivity.Channels.KrausChannel

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]

def holevoBits (T : KrausChannel ι ο κ) : ℝ := T.holevo / Real.log 2

@[simp] theorem holevoBits_def (T : KrausChannel ι ο κ) :
    T.holevoBits = T.holevo / Real.log 2 := rfl

theorem holevoBits_nonneg [Nonempty ι] [Nonempty ο] (T : KrausChannel ι ο κ) :
    0 ≤ T.holevoBits :=
  div_nonneg T.holevo_nonneg Scalar.log_two_pos.le
end Nonadditivity.Channels.KrausChannel
end
end

section

/- Nonadditivity.ActualConsequences -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/
noncomputable section

namespace Nonadditivity.ActualConsequences

open Filter Topology
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped BigOperators Matrix ComplexOrder

/-- A packaged finite quantum channel, retaining its genuine Kraus CPTP map
and all finite Hilbert-space and environment indices. -/
structure FiniteQuantumChannel where
  Input : Type
  Output : Type
  Environment : Type
  inputFinite : Fintype Input
  inputDecidable : DecidableEq Input
  inputNonempty : Nonempty Input
  outputFinite : Fintype Output
  outputDecidable : DecidableEq Output
  outputNonempty : Nonempty Output
  environmentFinite : Fintype Environment
  channel : @KrausChannel Input Output Environment inputFinite inputDecidable outputFinite environmentFinite

attribute [instance] FiniteQuantumChannel.inputFinite FiniteQuantumChannel.inputDecidable
  FiniteQuantumChannel.inputNonempty FiniteQuantumChannel.outputFinite
  FiniteQuantumChannel.outputDecidable FiniteQuantumChannel.outputNonempty
  FiniteQuantumChannel.environmentFinite

namespace FiniteQuantumChannel

/-- Package a concrete channel without changing its input, output, or map. -/
def ofKraus {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] [Fintype κ]
    (T : KrausChannel ι ο κ) : FiniteQuantumChannel where
  Input := ι
  Output := ο
  Environment := κ
  inputFinite := inferInstance
  inputDecidable := inferInstance
  inputNonempty := inferInstance
  outputFinite := inferInstance
  outputDecidable := inferInstance
  outputNonempty := inferInstance
  environmentFinite := inferInstance
  channel := T

def chi (T : FiniteQuantumChannel) : ℝ := T.channel.holevoBits

def chiTwo (T : FiniteQuantumChannel) : ℝ := (T.channel.tensor T.channel).holevoBits

def gap (T : FiniteQuantumChannel) : ℝ := T.chiTwo - 2 * T.chi

def twoUseRatio (T : FiniteQuantumChannel) : ℝ := T.chiTwo / (2 * T.chi)

end FiniteQuantumChannel
end Nonadditivity.ActualConsequences
end
end

section

/- Nonadditivity.RegularizedHolevo -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/
noncomputable section

namespace Nonadditivity.RegularizedHolevo

open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.ActualConsequences
open scoped Matrix ComplexOrder BigOperators

universe u

/-- Index of a genuine positive tensor power. Index `n` represents `n+1` factors. -/
def PositiveTensorIndex (ι : Type u) : ℕ → Type u
  | 0 => ι
  | n + 1 => PositiveTensorIndex ι n × ι

instance positiveTensorIndexFintype (ι : Type u) [Fintype ι] :
    (n : ℕ) → Fintype (PositiveTensorIndex ι n)
  | 0 => inferInstanceAs (Fintype ι)
  | n + 1 => by
    change Fintype (PositiveTensorIndex ι n × ι)
    letI := positiveTensorIndexFintype ι n
    infer_instance

instance positiveTensorIndexDecidableEq (ι : Type u) [DecidableEq ι] :
    (n : ℕ) → DecidableEq (PositiveTensorIndex ι n)
  | 0 => inferInstanceAs (DecidableEq ι)
  | n + 1 => by
    change DecidableEq (PositiveTensorIndex ι n × ι)
    letI := positiveTensorIndexDecidableEq ι n
    infer_instance

instance positiveTensorIndexNonempty (ι : Type u) [Nonempty ι] :
    (n : ℕ) → Nonempty (PositiveTensorIndex ι n)
  | 0 => inferInstanceAs (Nonempty ι)
  | n + 1 => by
    change Nonempty (PositiveTensorIndex ι n × ι)
    let _ := positiveTensorIndexNonempty ι n
    infer_instance

theorem positiveTensorIndex_card (ι : Type u) [Fintype ι] (n : ℕ) :
    Fintype.card (PositiveTensorIndex ι n) = Fintype.card ι ^ (n + 1) := by
  induction n with
  | zero =>
    change Fintype.card ι = Fintype.card ι ^ 1
    rw [pow_one]
  | succ n ih =>
    change Fintype.card (PositiveTensorIndex ι n × ι) = _
    rw [Fintype.card_prod, ih]
    exact (pow_succ _ _).symm

/-- Every positive tensor power is constructed from the actual channel Kraus data. -/
def positiveTensorPower {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : KrausChannel ι ο κ) :
    (n : ℕ) → KrausChannel (PositiveTensorIndex ι n) (PositiveTensorIndex ο n)
      (PositiveTensorIndex κ n)
  | 0 => T
  | n + 1 => (positiveTensorPower T n).tensor T

@[simp] theorem positiveTensorPower_zero {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : KrausChannel ι ο κ) : positiveTensorPower T 0 = T := rfl

@[simp] theorem positiveTensorPower_one {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : KrausChannel ι ο κ) : positiveTensorPower T 1 = T.tensor T := rfl

/-- The normalized Holevo information of the actual `n+1`-use tensor power. -/
def normalizedPowerHolevo {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : KrausChannel ι ο κ) (n : ℕ) : ℝ :=
  (positiveTensorPower T n).holevoBits / ((n + 1 : ℕ) : ℝ)

@[simp] theorem normalizedPowerHolevo_zero {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : KrausChannel ι ο κ) : normalizedPowerHolevo T 0 = T.holevoBits := by
  simp [normalizedPowerHolevo, positiveTensorPower, PositiveTensorIndex,
    positiveTensorIndexFintype, positiveTensorIndexDecidableEq]
  rfl

@[simp] theorem normalizedPowerHolevo_one {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
    (T : KrausChannel ι ο κ) : normalizedPowerHolevo T 1 = (T.tensor T).holevoBits / 2 := rfl

/-- Output dimension bounds every normalized power, with no assumed Holevo
superadditivity, covariance, or tensor-basis invariance. -/
theorem normalizedPowerHolevo_le {ι ο κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] [Fintype κ]
    (T : KrausChannel ι ο κ) (n : ℕ) :
    normalizedPowerHolevo T n ≤ Scalar.log2 (Fintype.card ο) := by
  have hh := (positiveTensorPower T n).holevo_le_of_output_entropy
    (fun ρ => ((positiveTensorPower T n).output ρ).vonNeumann_nonneg)
  simp only [sub_zero, positiveTensorIndex_card, Nat.cast_pow, Real.log_pow] at hh
  have hb := div_le_div_of_nonneg_right hh Scalar.log_two_pos.le
  have hb' : (positiveTensorPower T n).holevoBits ≤
      ((n + 1 : ℕ) : ℝ) * Scalar.log2 (Fintype.card ο) := by
    simpa only [KrausChannel.holevoBits, Scalar.log2, mul_div_assoc] using hb
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold normalizedPowerHolevo
  apply (div_le_iff₀ hn).2
  simpa only [mul_comm] using hb'

end Nonadditivity.RegularizedHolevo

namespace Nonadditivity.ActualConsequences.FiniteQuantumChannel

open Nonadditivity.RegularizedHolevo

/-- Supremum over all positive normalized actual tensor-power Holevo quantities. -/
def regularizedHolevo (T : FiniteQuantumChannel) : ℝ :=
  sSup (Set.range (normalizedPowerHolevo T.channel))

def regularizedGain (T : FiniteQuantumChannel) : ℝ := T.regularizedHolevo - T.chi

def regularizedRatio (T : FiniteQuantumChannel) : ℝ := T.regularizedHolevo / T.chi

theorem normalizedPowerHolevo_bddAbove (T : FiniteQuantumChannel) :
    BddAbove (Set.range (normalizedPowerHolevo T.channel)) := by
  refine ⟨Nonadditivity.Scalar.log2 (Fintype.card T.Output), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact normalizedPowerHolevo_le T.channel n

theorem normalizedPowerHolevo_le_regularized (T : FiniteQuantumChannel) (n : ℕ) :
    normalizedPowerHolevo T.channel n ≤ T.regularizedHolevo :=
  le_csSup T.normalizedPowerHolevo_bddAbove ⟨n, rfl⟩

theorem regularizedHolevo_le_log_output_dim (T : FiniteQuantumChannel) :
    T.regularizedHolevo ≤ Nonadditivity.Scalar.log2 (Fintype.card T.Output) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  exact normalizedPowerHolevo_le T.channel n

end Nonadditivity.ActualConsequences.FiniteQuantumChannel
end
end

section

/- Nonadditivity.TensorPowers -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/
namespace Nonadditivity.Channels.KrausChannel

open Nonadditivity.Entropy
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

noncomputable section

/-- Concrete tensor channels produce the concrete tensor of their product-input outputs. -/
theorem tensor_output {ι μ ο ν κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype ο] [DecidableEq ο] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [Fintype η]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (ρ : DensityMatrix ι) (σ : DensityMatrix μ) :
    (T.tensor S).output (ρ.tensor σ) = (T.output ρ).tensor (S.output σ) := by
  apply Nonadditivity.Channels.densityMatrix_ext
  exact T.tensor_map S ρ.matrix σ.matrix

/-- Entropy of a product-input block's actual output is the sum of output entropies. -/
theorem tensor_output_entropy {ι μ ο ν κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    [Fintype ο] [DecidableEq ο] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [Fintype η]
    (T : KrausChannel ι ο κ) (S : KrausChannel μ ν η)
    (ρ : DensityMatrix ι) (σ : DensityMatrix μ) :
    ((T.tensor S).output (ρ.tensor σ)).vonNeumann =
      (T.output ρ).vonNeumann + (S.output σ).vonNeumann := by
  rw [tensor_output, DensityMatrix.tensor_entropy]
end

end Nonadditivity.Channels.KrausChannel
end

section

/- Nonadditivity.HolevoTensorSuperadditivity -/
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/
noncomputable section

namespace Nonadditivity

open Entropy Channels Channels.KrausChannel
open scoped BigOperators Kronecker Matrix

namespace StateEnsembles

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

/-- An ensemble with an arbitrary finite label type, represented in the defining
`Fin`-indexed collection without changing its weights or states. -/
def Ensemble.ofFinite {α : Type*} [Fintype α] {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) : Ensemble outputs where
  size := Fintype.card α
  weight := p ∘ (Fintype.equivFin α).symm
  weight_nonneg := fun a => hp ((Fintype.equivFin α).symm a)
  weight_sum := ((Fintype.equivFin α).symm.sum_comp p).trans hsum
  state := ρ ∘ (Fintype.equivFin α).symm
  state_mem := fun a => hρ ((Fintype.equivFin α).symm a)

theorem Ensemble.ofFinite_average {α : Type*} [Fintype α]
    {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) :
    (Ensemble.ofFinite p hp hsum ρ hρ).average = DensityMatrix.mixture p hp hsum ρ := by
  apply DensityMatrix.ext
  exact (Fintype.equivFin α).symm.sum_comp (fun a => (p a : ℂ) • (ρ a).matrix)

theorem Ensemble.ofFinite_information {α : Type*} [Fintype α]
    {outputs : Set (DensityMatrix ι)}
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (ρ : α → DensityMatrix ι) (hρ : ∀ a, ρ a ∈ outputs) :
    (Ensemble.ofFinite p hp hsum ρ hρ).information =
      (DensityMatrix.mixture p hp hsum ρ).vonNeumann - ∑ a, p a * (ρ a).vonNeumann := by
  unfold Ensemble.information
  rw [Ensemble.ofFinite_average]
  congr 1
  exact (Fintype.equivFin α).symm.sum_comp (fun a => p a * (ρ a).vonNeumann)

/-- Relabel all output states of an ensemble by the same basis equivalence. -/
def Ensemble.reindex {outputs : Set (DensityMatrix ι)} (e : Ensemble outputs)
    (u : ι ≃ μ) : Ensemble ((fun ρ => ρ.reindex u) '' outputs) where
  size := e.size
  weight := e.weight
  weight_nonneg := e.weight_nonneg
  weight_sum := e.weight_sum
  state := fun a => (e.state a).reindex u
  state_mem := fun a => ⟨e.state a, e.state_mem a, rfl⟩

theorem Ensemble.reindex_average {outputs : Set (DensityMatrix ι)}
    (e : Ensemble outputs) (u : ι ≃ μ) :
    (e.reindex u).average = e.average.reindex u := by
  apply DensityMatrix.ext
  ext a b
  simp only [Ensemble.average, Ensemble.reindex, DensityMatrix.mixture_matrix,
    DensityMatrix.reindex, Matrix.reindex_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.submatrix_apply]

@[simp] theorem Ensemble.reindex_information {outputs : Set (DensityMatrix ι)}
    (e : Ensemble outputs) (u : ι ≃ μ) : (e.reindex u).information = e.information := by
  unfold Ensemble.information
  rw [Ensemble.reindex_average, DensityMatrix.reindex_entropy]
  simp only [Ensemble.reindex, DensityMatrix.reindex_entropy]
  rfl

@[simp] theorem density_reindex_symm (ρ : DensityMatrix ι) (u : ι ≃ μ) :
    (ρ.reindex u).reindex u.symm = ρ := by
  apply DensityMatrix.ext
  ext a b
  simp [DensityMatrix.reindex, Matrix.reindex_apply]

theorem quantity_reindex_le [Nonempty ι] [Nonempty μ]
    {outputs : Set (DensityMatrix ι)} (hne : outputs.Nonempty) (u : ι ≃ μ) :
    quantity outputs ≤ quantity ((fun ρ => ρ.reindex u) '' outputs) := by
  apply csSup_le
  · obtain ⟨ρ, hρ⟩ := hne
    exact ⟨_, singleton ρ hρ, rfl⟩
  · rintro _ ⟨e, rfl⟩
    change e.information ≤ _
    rw [← e.reindex_information u]
    exact le_csSup (information_bddAbove _) ⟨e.reindex u, rfl⟩

/-- The ensemble supremum is exactly invariant under an output basis change. -/
theorem quantity_reindex [Nonempty ι] [Nonempty μ]
    {outputs : Set (DensityMatrix ι)} (hne : outputs.Nonempty) (u : ι ≃ μ) :
    quantity ((fun ρ => ρ.reindex u) '' outputs) = quantity outputs := by
  apply le_antisymm
  · have h := quantity_reindex_le (hne.image ((fun ρ => ρ.reindex u))) u.symm
    have he : ((fun ρ => ρ.reindex u.symm) '' ((fun ρ => ρ.reindex u) '' outputs)) =
        outputs := by
      ext ρ
      constructor
      · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
        simpa using hσ
      · intro hρ
        exact ⟨ρ.reindex u, ⟨ρ, hρ, rfl⟩, density_reindex_symm ρ u⟩
    rwa [he] at h
  · exact quantity_reindex_le hne u

end StateEnsembles

namespace Channels.KrausChannel

variable {ι ο κ μ ν η : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] [Fintype η]
/-- Equivalent input/output bases do not change the Holevo quantity. -/
theorem holevo_reindex [Nonempty ι] [Nonempty ο] [Nonempty μ] [Nonempty ν]
    (T : KrausChannel ι ο κ) (ei : ι ≃ μ) (eo : ο ≃ ν) :
    (T.reindex ei eo).holevo = T.holevo := by
  have he : (T.reindex ei eo).outputs = (fun ρ => ρ.reindex eo) '' T.outputs := by
    ext σ
    constructor
    · rintro ⟨ρ, rfl⟩
      refine ⟨T.output (ρ.reindex ei.symm), ⟨_, rfl⟩, ?_⟩
      apply DensityMatrix.ext
      have h := T.reindex_map ei eo (ρ.reindex ei.symm).matrix
      simpa [DensityMatrix.reindex, Matrix.reindex_apply] using h.symm
    · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
      refine ⟨ρ.reindex ei, ?_⟩
      apply DensityMatrix.ext
      exact T.reindex_map ei eo ρ.matrix
  unfold holevo
  rw [he, StateEnsembles.quantity_reindex T.outputs_nonempty eo]

theorem holevo_eq_of_map_eq (T : KrausChannel ι ο κ) (S : KrausChannel ι ο η)
    (h : ∀ X, T.map X = S.map X) : T.holevo = S.holevo := by
  have ho : T.output = S.output := by
    funext ρ
    apply DensityMatrix.ext
    exact h ρ.matrix
  unfold holevo outputs
  rw [ho]
end Channels.KrausChannel
end Nonadditivity
end
end


