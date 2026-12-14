-- Prove2me | Definitions.hex_5c.hex_4a.Def_QPCFlags
-- name    : QPCFlags
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:37:25.299855+00:00
-- url     : https://prove2.me/theorems/5c4a5ef7-ebb6-5fd5-aa67-86aa13a5f407
-- title:
--   Flagged channels and marginal entropy
-- statement:
--   A public classical flag separates the output into orthogonal blocks. The entropy formulas evaluate the receiver and environment on each block and bound the effect of adding a finite register.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Noncomputability.SharingBranch, Noncomputability.SharingFlags, Noncomputability.FlagConverse, Noncomputability.PurityModel, Noncomputability.DataKey.

import Definitions.hex_7b.hex_cc.Def_QPCEntropy
import Definitions.hex_f0.hex_fb.Def_QPCBlocks
import Mathlib.Data.Matrix.Basis

/- Noncomputability.SharingBranch -/
section
namespace Noncomputability.Sharing

open Nonadditivity Entropy Channels QIT
open scoped Kronecker
noncomputable section

section Split

variable {I E B : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype B]
  (V : KrausChannel I (E × B) (Unit × Unit))

/-- Send E to the environment and B to the receiver. -/
def discardFirst : KrausChannel I B E where
  kraus := fun e => Matrix.of fun b a => V.kraus ((),()) (e,b) a
  complete := by
    ext i j
    have h := congrArg (fun M : CMatrix I => M i j) V.complete
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply] at h ⊢
    exact h

theorem discardFirst_complementary (ρ : CMatrix I) :
    (discardFirst V).complementary.map ρ = QIT.partialTraceB (V.map ρ) := by
  ext e f
  simp only [discardFirst, KrausChannel.complementary, KrausChannel.map, QIT.partialTraceB,
    Fintype.sum_prod_type, Fintype.sum_unique, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
end Split
end
end Noncomputability.Sharing
end

/- Noncomputability.SharingFlags -/
section
namespace Noncomputability.Sharing

open Nonadditivity Entropy Channels
open scoped Kronecker ComplexOrder
noncomputable section

/-- A finite probability law, including laws with zero or unequal weights. -/
structure FlagLaw (F : Type) [Fintype F] where
  weight : F → ℝ
  nonneg : ∀ f, 0 ≤ weight f
  sum_one : ∑ f, weight f = 1

variable {F : Type} [Fintype F] [DecidableEq F] (p : FlagLaw F)

omit [DecidableEq F] in
include p in
theorem FlagLaw.nonempty : Nonempty F := by
  by_contra h
  haveI : IsEmpty F := not_nonempty_iff.mp h
  have hs := p.sum_one
  simp at hs

section Flags
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
  (T : F → KrausChannel I B E)

/-- Insert a fixed orthogonal flag into the receiver's output. -/
private def tag (f : F) (A : Matrix B I ℂ) : Matrix (F × B) I ℂ :=
  fun y i => if y.1 = f then A y.2 i else 0

omit [Fintype I] [DecidableEq I] in
private theorem tag_gram (f : F) (A : Matrix B I ℂ) :
    (tag f A).conjTranspose * tag f A = A.conjTranspose * A := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem f (Finset.mem_univ f)]
  · simp [tag, Matrix.mul_apply]
  · intro g _ h
    simp [tag, h]

omit [DecidableEq I] [Fintype I] in
private theorem tagged_weight (f : F) (A : Matrix B I ℂ) :
    ((Real.sqrt (p.weight f) : ℂ) • tag f A).conjTranspose *
      ((Real.sqrt (p.weight f) : ℂ) • tag f A) =
    (p.weight f : ℂ) • (A.conjTranspose * A) := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, tag_gram]
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg f)]

/-- The public random branch with identical receiver and environment flags. -/
def flagged : KrausChannel I (F × B) (F × E) where
  kraus z := (Real.sqrt (p.weight z.1) : ℂ) • tag z.1 ((T z.1).kraus z.2)
  complete := by
    rw [Fintype.sum_prod_type]
    simp only [tagged_weight, ← Finset.smul_sum, KrausChannel.complete]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, p.sum_one, Complex.ofReal_one, one_smul]

omit [DecidableEq I] [Fintype B] in
private theorem tag_entry (f g h : F) (A : Matrix B I ℂ) (X : Matrix I I ℂ) (b c : B) :
    (((Real.sqrt (p.weight h) : ℂ) • tag h A) * X *
      ((Real.sqrt (p.weight h) : ℂ) • tag h A).conjTranspose) (f,b) (g,c) =
    if f = h then if g = h then
      (p.weight h : ℂ) * (A * X * A.conjTranspose) b c else 0 else 0 := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hw : star (Real.sqrt (p.weight h) : ℂ) * (Real.sqrt (p.weight h) : ℂ) =
      (p.weight h : ℂ) := by simp [← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg h)]
  rw [hw]
  by_cases hf : f = h <;> by_cases hg : g = h <;>
    simp [tag, Matrix.mul_apply, hf, hg]

theorem flagged_kraus (f g : F) (e : E) (b : B) (i : I) :
    (flagged p T).kraus (f,e) (g,b) i =
      if g = f then (Real.sqrt (p.weight f) : ℂ) * (T f).kraus e b i else 0 := by
  by_cases h : g = f <;> simp [flagged, tag, h]

theorem flagged_entry (X : Matrix I I ℂ) (f g : F) (b c : B) :
    (flagged p T).map X (f,b) (g,c) =
      if f = g then (p.weight f : ℂ) * (T f).map X b c else 0 := by
  rw [KrausChannel.map, Matrix.sum_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem f (Finset.mem_univ f)]
  · by_cases h : f = g
    · subst g
      simp only [flagged, tag_entry, if_true, KrausChannel.map, Matrix.sum_apply, Finset.mul_sum]
    · simp only [flagged, tag_entry, if_true, if_neg h, if_neg (Ne.symm h), Finset.sum_const_zero]
  · intro t _ h
    simp only [flagged, tag_entry, if_neg (Ne.symm h), Finset.sum_const_zero]

private theorem kraus_ext (V W : KrausChannel I B E) (h : V.kraus = W.kraus) : V = W := by
  cases V
  cases W
  congr

theorem flagged_complementary :
    (flagged p T).complementary = flagged p (fun f => (T f).complementary) := by
  apply kraus_ext
  funext ⟨f,b⟩
  ext ⟨g,e⟩ i
  by_cases h : f = g
  · subst g
    rfl
  · simp [KrausChannel.complementary, flagged, tag, h, Ne.symm h]
end Flags
end
end Noncomputability.Sharing
end

/- Noncomputability.FlagConverse -/
section
noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Entropy Channels StateEnsembles
open Finset

section Flags

variable {F I B E : Type} [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
  (p : FlagLaw F) (T : F → KrausChannel I B E)

theorem entropy_flagged_output (ρ : DensityMatrix I) :
    ((flagged p T).output ρ).vonNeumann =
      shannon p.weight + ∑ f, p.weight f * ((T f).output ρ).vonNeumann := by
  apply FlagEntropy.entropy_of_flags p.weight p.nonneg p.sum_one (fun f => (T f).output ρ)
  · intro f i j
    simp only [KrausChannel.output_matrix, flagged_entry, if_true]
  · intro f g h i j
    simp only [KrausChannel.output_matrix, flagged_entry, if_neg h]
end Flags
end Noncomputability.Sharing
end
end

/- Noncomputability.PurityModel -/
section
noncomputable section
namespace Noncomputability.Purity

open Nonadditivity Finset
open scoped Matrix

variable {n L : ℕ} {D I A V U W : Type}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype U] [Fintype W]

/-- The same positive trace-one matrix in the spectral purity library. -/
def density (ρ : QIT.State A) : Entropy.DensityMatrix A :=
  ⟨ρ.matrix, ρ.pos, ρ.trace_eq_one⟩
end Noncomputability.Purity
end
end

/- Noncomputability.DataKey -/
section
noncomputable section
namespace Noncomputability.Sharing

open Nonadditivity Entropy Channels QIT

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]

section Reference
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D]

/-- A channel on the second register disappears after that register is
traced out. The input matrix need not be a tensor product. -/
theorem partialTraceB_tensor_map (N : KrausChannel I E K) {H : Type} [Fintype H]
    (R : KrausChannel A D H) (X : CMatrix (I × A)) :
    QIT.partialTraceB ((N.tensor R).map X) = N.map (QIT.partialTraceB X) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [KrausChannel.map_zero, show QIT.partialTraceB (0 : CMatrix (I × A)) = 0 from
      Matrix.ext fun i j ↦ by simp [QIT.partialTraceB], KrausChannel.map_zero]
    ext i j
    simp [QIT.partialTraceB]
  | h_add X Y hX hY =>
    rw [KrausChannel.map_add, QIT.partialTraceB_add, QIT.partialTraceB_add,
      KrausChannel.map_add, hX, hY]
  | h_std_basis i j x =>
    obtain ⟨a,b⟩ := i
    obtain ⟨a',b'⟩ := j
    rw [← mul_one x, ← Matrix.single_kronecker_single, KrausChannel.tensor_map]
    let U := Matrix.single a a' x
    let V := Matrix.single b b' (1 : ℂ)
    change QIT.partialTraceB (Matrix.kronecker (N.map U) (R.map V)) =
      N.map (QIT.partialTraceB (Matrix.kronecker U V))
    rw [QIT.partialTraceB_kronecker (N.map U) (R.map V), QIT.partialTraceB_kronecker U V,
      KrausChannel.trace_map]
    exact (N.map_smul V.trace U).symm

variable (N : KrausChannel I E D) (A : Type) [Fintype A] [DecidableEq A]

/-- Keep the Stinespring environment of N and a reference A, tracing out E. -/
def dataChannel : KrausChannel (I × A) (D × A) E :=
  discardFirst ((N.stinespringChannel.tensor (KrausChannel.identity (ι := A))).reindex
    (Equiv.refl _) (Equiv.prodAssoc E D A))

theorem dataChannel_map (X : CMatrix (I × A)) :
    (dataChannel N A).map X =
      (N.complementary.tensor (KrausChannel.identity (ι := A))).map X := by
  simp only [KrausChannel.map, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

/-- The other marginal is N applied to the original input marginal. -/
theorem dataChannel_complementary (X : CMatrix (I × A)) :
    (dataChannel N A).complementary.map X = N.map (QIT.partialTraceB X) := by
  let M := N.stinespringChannel.tensor (KrausChannel.identity (ι := A))
  have hM : (M.reindex (Equiv.refl _) (Equiv.prodAssoc E D A)).map X =
      Matrix.reindex (Equiv.prodAssoc E D A) (Equiv.prodAssoc E D A) (M.map X) :=
    M.reindex_map (Equiv.refl _) (Equiv.prodAssoc E D A) X
  rw [dataChannel, discardFirst_complementary, hM]
  apply Matrix.ext
  intro i j
  refine Eq.trans ?_ (N.stinespring_partialTrace_environment (QIT.partialTraceB X) i j)
  rw [← partialTraceB_tensor_map N.stinespringChannel (KrausChannel.identity (ι := A)) X]
  change (∑ z : D × A, M.map X ((i,z.1),z.2) ((j,z.1),z.2)) =
    ∑ d : D, ∑ a : A, M.map X ((i,d),a) ((j,d),a)
  rw [Fintype.sum_prod_type]
end Reference
end Noncomputability.Sharing
end
end

/- CapacityGap.DeterministicExceptional -/
section
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open scoped BigOperators

/-- Discarding the exceptional output costs at most twice its log dimension,
even when each codeword is entangled across the good and exceptional systems. -/
theorem holevo_le_marginal_add_two_log_card {ι E G : Type*}
    [Fintype ι] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
    (ensemble : QIT.Ensemble ι (E × G)) :
    ensemble.holevoInformation ≤ ensemble.marginalBipartiteB.holevoInformation +
      2 * QIT.log2 (Fintype.card E) := by
  classical
  let L := QIT.log2 (Fintype.card E)
  have h₁ := ensemble.averageState.conditionalEntropy_le_log_card_left
  rw [QIT.State.conditionalEntropy_eq] at h₁
  have h₂ (i : ι) : -L ≤ (ensemble.states i).vonNeumann -
      (ensemble.states i).marginalB.vonNeumann :=
    (ensemble.states i).conditionalEntropy_neg_log_card_left_le
  have weights : (∑ i, (ensemble.probs i).toReal) = 1 := by
    exact_mod_cast ensemble.weights_sum
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => mul_le_mul_of_nonneg_left (h₂ i) (ensemble.probs i).coe_nonneg)
  simp only [← Finset.sum_mul, weights, one_mul, mul_sub, Finset.sum_sub_distrib] at hsum
  simp only [QIT.Ensemble.holevoInformation, QIT.Ensemble.marginalBipartiteB_averageState]
  dsimp only [QIT.Ensemble.marginalBipartiteB]
  dsimp [L] at hsum
  linarith

open Channels Entropy StateEnsembles
open scoped Kronecker

variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]

private theorem partialTraceA_zero (a b : Type*) [Fintype a] :
    QIT.partialTraceA (a := a) (b := b) 0 = 0 := by
  ext i j
  simp [QIT.partialTraceA]

omit [DecidableEq E] [DecidableEq G] in
/-- On arbitrary inputs, tracing out the first output of a product channel
is exactly the good channel applied to the second input marginal. -/
theorem partialTraceA_tensor_map (T : KrausChannel A E K) (S : KrausChannel B G H)
    (X : Matrix (A × B) (A × B) ℂ) :
    QIT.partialTraceA ((T.tensor S).map X) = S.map (QIT.partialTraceA X) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [KrausChannel.map_zero, partialTraceA_zero E G, partialTraceA_zero A B, KrausChannel.map_zero]
  | h_add X Y hX hY => simp only [KrausChannel.map_add, QIT.partialTraceA_add, hX, hY]
  | h_std_basis i j x =>
    obtain ⟨a, b⟩ := i
    obtain ⟨a', b'⟩ := j
    rw [← mul_one x, ← Matrix.single_kronecker_single, KrausChannel.tensor_map]
    let U := Matrix.single a a' x
    let V := Matrix.single b b' (1 : ℂ)
    change QIT.partialTraceA (Matrix.kronecker (T.map U) (S.map V)) =
      S.map (QIT.partialTraceA (Matrix.kronecker U V))
    rw [QIT.partialTraceA_kronecker (T.map U) (S.map V),
      QIT.partialTraceA_kronecker U V, KrausChannel.trace_map]
    exact (S.map_smul _ _).symm
end Nonadditivity.DeterministicCatalogue
end
end


