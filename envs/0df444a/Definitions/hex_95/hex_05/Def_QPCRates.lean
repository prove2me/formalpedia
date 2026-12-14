-- Prove2me | Definitions.hex_95.hex_05.Def_QPCRates
-- name    : QPCRates
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:37:52.171188+00:00
-- url     : https://prove2.me/theorems/950549af-4823-592d-8110-cdf498b517dc
-- title:
--   Entropy identities for channels that add a rational rate
-- statement:
--   A transmitted register contributes at most its log dimension. On an erasure branch, complementary entropy inequalities give a matching bound after averaging the flags. The resulting auxiliary channels increase the coherent and private information optima by a prescribed nonnegative rational number of bits.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.Choi, Positivity.Flag, Positivity.SendUpper, Positivity.Condition, Positivity.SendPrivate.

import Definitions.hex_5c.hex_4a.Def_QPCFlags
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/- Positivity.Choi -/
section
/-!
# Quantum and private information from the unnormalized Choi matrix

For a factorization ρ = A A†, purify the input with coefficient matrix A.
The joint reference and receiver density is determined by the channel map.
Its entropy is the entropy of the complementary output, even for nonminimal
dilations whose environment dimensions need not agree.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels RegularizedHolevo
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

section Dilation
variable {I O K L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]

private def coeff (N : KrausChannel I O K) (A : Matrix I I ℂ) :
    Matrix (O × I) K ℂ := fun p e => (N.kraus e * A) p.1 p.2

omit [DecidableEq O] [DecidableEq K] in
private theorem receiver (N : KrausChannel I O K) (A : Matrix I I ℂ) (p q : O × I) :
    (coeff N A * (coeff N A)ᴴ) p q =
    N.map (Matrix.vecMulVec (fun i => A i p.2) (star (fun j => A j q.2))) p.1 q.1 := by
  simp only [KrausChannel.map, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.sum_apply, Matrix.vecMulVec_apply, coeff, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
    Pi.star_apply, star_sum, star_mul]

omit [DecidableEq O] [DecidableEq K] in
private theorem environment (N : KrausChannel I O K) (A : Matrix I I ℂ) :
    N.complementary.map (A * Aᴴ) = ((coeff N A)ᴴ * coeff N A).transpose := by
  ext e f
  rw [N.complementary_map_entry, ← Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.conjTranspose_mul]
  simp only [Matrix.transpose_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, coeff, mul_comm]

private theorem coeff_entropy (N : KrausChannel I O K) (ρ : DensityMatrix I)
    (A : Matrix I I ℂ) (ha : A * Aᴴ = ρ.matrix) :
    ∃ h, (N.complementary.output ρ).vonNeumann = (bipartiteLeft (coeff N A) h).vonNeumann := by
  have hm : (N.complementary.output ρ).matrix = ((coeff N A)ᴴ * coeff N A).transpose := by
    change N.complementary.map ρ.matrix = _
    rw [← ha, environment]
  have ht := (N.complementary.output ρ).normalized
  rw [hm, Matrix.trace_transpose, Matrix.trace_mul_comm] at ht
  refine ⟨ht, ?_⟩
  rw [bipartite_physical_reductions_entropy_eq]
  exact congrArg DensityMatrix.vonNeumann (DensityMatrix.ext hm)

/-- The complementary entropy of a mixed input depends only on the channel map. -/
theorem complement_entropy_eq (N : KrausChannel I O K) (M : KrausChannel I O L)
    (h : ∀ X, N.map X = M.map X) (ρ : DensityMatrix I) :
    (N.complementary.output ρ).vonNeumann = (M.complementary.output ρ).vonNeumann := by
  let A := CFC.sqrt ρ.matrix
  have hs : Aᴴ = A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian.eq
  have ha : A * Aᴴ = ρ.matrix := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self ρ.matrix ρ.positive.nonneg
  obtain ⟨u, hu⟩ := coeff_entropy N ρ A ha
  obtain ⟨v, hv⟩ := coeff_entropy M ρ A ha
  rw [hu, hv]
  apply congrArg DensityMatrix.vonNeumann
  apply DensityMatrix.ext
  change coeff N A * (coeff N A)ᴴ = coeff M A * (coeff M A)ᴴ
  ext p q
  rw [receiver, receiver, h]

theorem coherent_eq_of_map (N : KrausChannel I O K) (M : KrausChannel I O L)
    (h : ∀ X, N.map X = M.map X) : coherent N = coherent M := by
  funext ρ
  have hs : N.output ρ = M.output ρ := DensityMatrix.ext (h ρ.matrix)
  rw [coherent, coherent, hs, complement_entropy_eq N M h]

theorem privateDifference_eq_of_map (N : KrausChannel I O K) (M : KrausChannel I O L)
    (h : ∀ X, N.map X = M.map X) : privateDifference N = privateDifference M := by
  funext e
  rw [privateDifference_eq, privateDifference_eq, coherent_eq_of_map N M h]

end Dilation

theorem blocks_eq_of_code {T S : Channel} {s : MatrixCode}
    (hT : Encodes s T) (hS : Encodes s S) (n : ℕ) :
    T.q n = S.q n ∧ T.p n = S.p n := by
  obtain ⟨i,o,k,hi,ho,N⟩ := T
  obtain ⟨i',o',k',hi',ho',M⟩ := S
  have ei : i = i' := hT.dims.1.symm.trans hS.dims.1
  have eo : o = o' := hT.dims.2.symm.trans hS.dims.2
  subst i' o'
  have he : ∀ X, (positiveTensorPower N n).map X = (positiveTensorPower M n).map X := by
    apply Channel.map_eq_of_units
    intro a b
    ext x y : 1
    exact (hT.power_entry n a b x y).trans (hS.power_entry n a b x y).symm
  simp only [q, p, quantumInfo, privateInfo, coherent_eq_of_map _ _ he,
    privateDifference_eq_of_map _ _ he, and_self]

theorem capacities_eq_of_code {T S : Channel} {s : MatrixCode}
    (hT : Encodes s T) (hS : Encodes s S) :
    T.Q = S.Q ∧ T.P = S.P := by
  have hq : T.q = S.q := funext fun n => (blocks_eq_of_code hT hS n).1
  have hp : T.p = S.p := funext fun n => (blocks_eq_of_code hT hS n).2
  rw [Q, Q, P, P, hq, hp]
  exact ⟨rfl, rfl⟩

end CapacityPositivity
end
end

/- Positivity.Flag -/
section
/-!
# A public branch flag and the one-use rate increment

The two branches have the same receiver and environment dimensions. In
the transmission branch one environment basis vector is used. In the other
branch the input basis label is copied to the receiver and environment.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels StateEnsembles
open scoped Matrix

section Public
variable {F I B E : Type} [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

/-- A public, input-independent flag contributes the same entropy to both outputs. -/
theorem coherent_public (p : FlagLaw F) (T : F → KrausChannel I B E) (ρ : DensityMatrix I) :
    coherent (flagged p T) ρ = ∑ f, p.weight f * coherent (T f) ρ := by
  rw [coherent, flagged_complementary, entropy_flagged_output, entropy_flagged_output,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [coherent, mul_sub]

theorem private_public (p : FlagLaw F) (T : F → KrausChannel I B E) (e : Signals I) :
    privateDifference (flagged p T) e = ∑ f, p.weight f * privateDifference (T f) e := by
  simp only [privateDifference_eq, coherent_public, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i f => e.weight i * (p.weight f * coherent (T f) (e.state i)))]
  simp only [mul_left_comm (p.weight _)]

end Public

section Basis
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Copying a basis has identical marginals. -/
def copyBasis (I : Type) [Fintype I] [DecidableEq I] : KrausChannel I I I where
  kraus i := Matrix.single i i 1
  complete := by simp [Matrix.sum_single_one]

theorem copyBasis_map (X : Matrix I I ℂ) :
    (copyBasis I).map X = Matrix.diagonal (fun i => X i i) := by
  simp [KrausChannel.map, copyBasis, Matrix.sum_single_eq_diagonal]

theorem copyBasis_complement (I : Type) [Fintype I] [DecidableEq I] :
    (copyBasis I).complementary = copyBasis I := by
  apply KrausChannel.ext
  funext i
  ext j k
  by_cases h : i = j
  · subst j
    rfl
  · simp [copyBasis, KrausChannel.complementary, Matrix.single_apply, h, Ne.symm h]

/-- The identity channel padded to a common environment. -/
def sendBasis (u : I) : KrausChannel I I I where
  kraus i := if i = u then 1 else 0
  complete := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
    · simp
    · intro i _ hi
      simp [hi]

theorem sendBasis_map (u : I) (X : Matrix I I ℂ) : (sendBasis u).map X = X := by
  rw [KrausChannel.map, Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
  · simp [sendBasis]
  · intro i _ hi
    simp [sendBasis, hi]

theorem coherent_send (u : I) (ρ : DensityMatrix I) :
    coherent (sendBasis u) ρ = ρ.vonNeumann := by
  let N : KrausChannel I I Unit := KrausChannel.identity
  have eq : ∀ X, (sendBasis u).map X = N.map X :=
    fun X => (sendBasis_map u X).trans (KrausChannel.identity_map X).symm
  have ho : N.output ρ = ρ := DensityMatrix.ext (KrausChannel.identity_map ρ.matrix)
  have he : (N.complementary.output ρ).vonNeumann = 0 := by
    apply le_antisymm _ (N.complementary.output ρ).vonNeumann_nonneg
    simpa using (N.complementary.output ρ).vonNeumann_le_log_dim
  rw [coherent_eq_of_map _ _ eq, coherent, ho, he, sub_zero]

def binaryFlag (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) : FlagLaw Bool where
  weight f := if f then a else 1 - a
  nonneg f := by cases f <;> simp [ha.1, ha.2]
  sum_one := by simp

def auxiliary (u : I) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    KrausChannel I (Bool × I) (Bool × I) :=
  flagged (binaryFlag a ha) fun b => if b then sendBasis u else copyBasis I

theorem auxiliary_coherent (u : I) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (ρ : DensityMatrix I) :
    coherent (auxiliary u a ha) ρ = a * ρ.vonNeumann := by
  have hz : coherent (copyBasis I) ρ = 0 := by rw [coherent, copyBasis_complement, sub_self]
  simp [auxiliary, coherent_public, binaryFlag, coherent_send, hz]

theorem auxiliary_optima (u : I) (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    quantumInfo (auxiliary u a ha) = a * Real.log (Fintype.card I) ∧
    privateInfo (auxiliary u a ha) = a * Real.log (Fintype.card I) := by
  let _ : Nonempty I := ⟨u⟩
  let R := auxiliary u a ha
  have hq : a * Real.log (Fintype.card I) ≤ quantumInfo R := by
    rw [← maximallyMixed_entropy, ← auxiliary_coherent u a ha]
    exact coherent_le_quantumInfo _ _
  have hp : privateInfo R ≤ a * Real.log (Fintype.card I) := by
    refine csSup_le ⟨_, spectralSignals (maximallyMixed I), rfl⟩ ?_
    rintro _ ⟨e, rfl⟩
    rw [privateDifference_eq]
    refine (sub_le_self _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (e.weight_nonneg i) ?_)).trans ?_
    · rw [show R = auxiliary u a ha from rfl, auxiliary_coherent]
      exact mul_nonneg ha.1 (e.state i).vonNeumann_nonneg
    · rw [show R = auxiliary u a ha from rfl, auxiliary_coherent]
      exact mul_le_mul_of_nonneg_left e.average.vonNeumann_le_log_dim ha.1
  have hm := quantumInfo_le_privateInfo R
  exact ⟨le_antisymm (hm.trans hp) hq, le_antisymm hp (hq.trans hm)⟩

end Basis
end CapacityPositivity
end
end

/- Positivity.SendUpper -/
section
/-!
# Appending a noiseless register

On a joint input, the environment of the product channel has the entropy
of the original environment on the input marginal. Subadditivity bounds
the increase in receiver entropy by the logarithm of the register size.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels FlagEntropy

variable {I O K J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

/-- The input to the first channel after tracing out the right register. -/
def discardRight (ρ : DensityMatrix (I × J)) : DensityMatrix I :=
  Purity.density (toState ρ).marginalA

theorem discardRight_entry (ρ : DensityMatrix (I × J)) (i i' : I) :
    (discardRight ρ).matrix i i' = ∑ j, ρ.matrix (i,j) (i',j) := rfl

private theorem entropy_discardRight [Nonempty J] (ρ : DensityMatrix (I × J)) :
    ρ.vonNeumann ≤ (discardRight ρ).vonNeumann + Real.log (Fintype.card J) := by
  have sub := (toState ρ).mutualInformation_nonneg
  unfold QIT.mutualInformation at sub
  have h := mul_le_mul_of_nonneg_right (sub_nonneg.mp sub) (Real.log_pos one_lt_two).le
  rw [add_mul, toState_entropy] at h
  exact h.trans (add_le_add (toState_entropy (discardRight ρ)).le
    ((toState_entropy (Purity.density (toState ρ).marginalB)).le.trans
      (Purity.density (toState ρ).marginalB).vonNeumann_le_log_dim))

/-- Use a dilation in which the sent register never reaches the environment. -/
private theorem send_environment (N : KrausChannel I O K) (u : J) (ρ : DensityMatrix (I × J)) :
    ((N.tensor (sendBasis u)).complementary.output ρ).vonNeumann =
      (N.complementary.output (discardRight ρ)).vonNeumann := by
  have eq : ∀ X, (N.tensor (sendBasis u)).map X = (dataChannel N.complementary J).map X := by
    apply Channel.map_eq_of_units
    rintro ⟨i,j⟩ ⟨i',j'⟩
    rw [dataChannel_map, ← mul_one (1 : ℂ), ← Matrix.single_kronecker_single,
      KrausChannel.tensor_map, KrausChannel.tensor_map, sendBasis_map, KrausChannel.identity_map]
    rfl
  rw [complement_entropy_eq _ _ eq]
  exact congrArg DensityMatrix.vonNeumann
    (DensityMatrix.ext (dataChannel_complementary N.complementary J ρ.matrix))

theorem coherent_send_upper [Nonempty J] (N : KrausChannel I O K) (u : J)
    (ρ : DensityMatrix (I × J)) :
    coherent (N.tensor (sendBasis u)) ρ ≤
      coherent N (discardRight ρ) + Real.log (Fintype.card J) := by
  have receiver : discardRight ((N.tensor (sendBasis u)).output ρ) =
      N.output (discardRight ρ) :=
    DensityMatrix.ext (partialTraceB_tensor_map N (sendBasis u) ρ.matrix)
  have h := entropy_discardRight ((N.tensor (sendBasis u)).output ρ)
  rw [receiver] at h
  rw [coherent, coherent, send_environment, sub_add_eq_add_sub]
  exact sub_le_sub h le_rfl

theorem quantumInfo_send_upper [Nonempty I] [Nonempty O] [Nonempty J]
    (N : KrausChannel I O K) (u : J) :
    quantumInfo (N.tensor (sendBasis u)) ≤ quantumInfo N + Real.log (Fintype.card J) := by
  refine csSup_le ⟨_, maximallyMixed (I × J), rfl⟩ ?_
  rintro _ ⟨ρ, rfl⟩
  exact (coherent_send_upper N u ρ).trans (add_le_add (coherent_le_quantumInfo N _) le_rfl)

end CapacityPositivity
end
end

/- Positivity.Condition -/
section
/-!
# Conditioning on a measured basis label

The restriction to the block indexed by `j` is positive and has trace
`outcome ρ j`. At a zero-probability outcome, the chosen conditional state
is maximally mixed and its weighted matrix vanishes.
-/

noncomputable section
namespace CapacityPositivity

open Nonadditivity.Entropy
open scoped ComplexOrder

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The unnormalized state left on `I` by the measurement of `J`. -/
def outcomeBlock (ρ : DensityMatrix (I × J)) (j : J) : Matrix I I ℂ :=
  ρ.matrix.submatrix (fun i => (i,j)) (fun i => (i,j))

theorem outcomeBlock_positive (ρ : DensityMatrix (I × J)) (j : J) :
    (outcomeBlock ρ j).PosSemidef := ρ.positive.submatrix (fun i => (i,j))

/-- Probability of observing `j` in the chosen basis. -/
def outcome (ρ : DensityMatrix (I × J)) (j : J) : ℝ := (outcomeBlock ρ j).trace.re

theorem outcome_nonneg (ρ : DensityMatrix (I × J)) (j : J) : 0 ≤ outcome ρ j :=
  positive_trace_re_nonneg _ (outcomeBlock_positive ρ j)

theorem outcome_sum (ρ : DensityMatrix (I × J)) : ∑ j, outcome ρ j = 1 := by
  have ht : ∑ j, (outcomeBlock ρ j).trace = ρ.matrix.trace := by
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [← Complex.one_re, ← ρ.normalized, ← ht, Complex.re_sum]
  rfl

variable [Nonempty I]

/-- Conditional state of `I` for outcome `j`. -/
def given (ρ : DensityMatrix (I × J)) (j : J) : DensityMatrix I :=
  normalizePositive _ (outcomeBlock_positive ρ j)

theorem outcome_given (ρ : DensityMatrix (I × J)) (j : J) (i i' : I) :
    (outcome ρ j : ℂ) * (given ρ j).matrix i i' = ρ.matrix (i,j) (i',j) :=
  congrArg (fun M : Matrix I I ℂ => M i i')
    (trace_smul_normalizePositive _ (outcomeBlock_positive ρ j))

end CapacityPositivity
end
end

/- Positivity.SendPrivate -/
section
/-!
# Private information with a noiseless register

Refine the ensemble label by the outcome of measuring the extra register.
The refined ensemble has exactly the reduced input as its average. Its mean
coherent information gives the term to subtract in the private bound.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles

variable {I O K J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] [Nonempty I]

/-- Keep the original label and the measured basis outcome together. -/
private def conditionedSignals (e : Signals (I × J)) : Signals I :=
  let label := (Fintype.equivFin (Fin e.size × J)).symm
  let w (p : Fin e.size × J) := e.weight p.1 * outcome (e.state p.1) p.2
  { size := Fintype.card (Fin e.size × J)
    weight := w ∘ label
    weight_nonneg := fun k => mul_nonneg (e.weight_nonneg _) (outcome_nonneg _ _)
    weight_sum := by
      refine (Equiv.sum_comp label w).trans ?_
      rw [Fintype.sum_prod_type]
      simpa only [w, ← Finset.mul_sum, outcome_sum, mul_one] using e.weight_sum
    state := fun k => given (e.state (label k).1) (label k).2
    state_mem := fun _ => Set.mem_univ _ }

private theorem conditionedSignals_sum {A : Type} [AddCommMonoid A]
    (e : Signals (I × J)) (f : ℝ → DensityMatrix I → A) :
    (∑ k, f ((conditionedSignals e).weight k) ((conditionedSignals e).state k)) =
      ∑ a, ∑ j, f (e.weight a * outcome (e.state a) j) (given (e.state a) j) := by
  let term (p : Fin e.size × J) :=
    f (e.weight p.1 * outcome (e.state p.1) p.2) (given (e.state p.1) p.2)
  exact (Equiv.sum_comp (Fintype.equivFin _).symm term).trans (Fintype.sum_prod_type term)

private theorem conditionedSignals_average (e : Signals (I × J)) :
    (conditionedSignals e).average = discardRight e.average := by
  apply DensityMatrix.ext
  apply Matrix.ext
  intro i i'
  rw [discardRight_entry]
  simp only [Ensemble.average, DensityMatrix.mixture_matrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine (conditionedSignals_sum e (fun w σ => (w : ℂ) * σ.matrix i i')).trans ?_
  rw [Finset.sum_comm]
  simp only [Complex.ofReal_mul, mul_assoc, outcome_given]

theorem privateInfo_send_upper_of_lower [Nonempty O] [Nonempty J]
    (N : KrausChannel I O K) (u : J)
    (h : ∀ ρ : DensityMatrix (I × J),
      (∑ j, outcome ρ j * coherent N (given ρ j)) ≤ coherent (N.tensor (sendBasis u)) ρ) :
    privateInfo (N.tensor (sendBasis u)) ≤ privateInfo N + Real.log (Fintype.card J) := by
  refine csSup_le ⟨_, spectralSignals (maximallyMixed (I × J)), rfl⟩ ?_
  rintro _ ⟨e, rfl⟩
  have low : (∑ k, (conditionedSignals e).weight k * coherent N ((conditionedSignals e).state k)) ≤
      ∑ i, e.weight i * coherent (N.tensor (sendBasis u)) (e.state i) := by
    refine (conditionedSignals_sum e (fun w σ => w * coherent N σ)).le.trans ?_
    apply Finset.sum_le_sum
    intro i _
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h _) (e.weight_nonneg i)
  have bound : privateDifference N (conditionedSignals e) ≤ privateInfo N :=
    le_csSup (private_bdd N) ⟨_, rfl⟩
  rw [privateDifference_eq, conditionedSignals_average] at bound
  rw [privateDifference_eq]
  refine (sub_le_sub (coherent_send_upper N u e.average) low).trans ?_
  rw [← sub_add_eq_add_sub]
  exact add_le_add bound le_rfl

end CapacityPositivity
end
end

/- Positivity.CopyPartner -/
section
/-!
# A basis-copying partner cannot increase either one-use optimum

Both outputs receive the same classical label. Condition on that label
in the coherent information and, for private information, update the
probability law of the original signals by Bayes' rule.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles
open scoped Matrix Kronecker

variable {I J O K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]

omit [Fintype I] [DecidableEq I] in
private theorem expand_blocks (X : Matrix (I × J) (I × J) ℂ) :
    X = ∑ j, ∑ k, X.submatrix (fun i => (i,j)) (fun i => (i,k)) ⊗ₖ Matrix.single j k (1 : ℂ) := by
  ext ⟨i,j⟩ ⟨i',k⟩ : 1
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

omit [DecidableEq O] [DecidableEq K] in
private theorem map_sum_channel {α : Type} [Fintype α] (N : KrausChannel I O K)
    (X : α → Matrix I I ℂ) : N.map (∑ a, X a) = ∑ a, N.map (X a) :=
  map_sum N.linearMap X Finset.univ

omit [DecidableEq O] [DecidableEq K] in
private theorem copy_entry (N : KrausChannel I O K) (X : Matrix (I × J) (I × J) ℂ)
    (j k : J) (a b : O) :
    (N.tensor (copyBasis J)).map X (a,j) (b,k) =
      if j = k then N.map (X.submatrix (fun i => (i,j)) (fun i => (i,j))) a b else 0 := by
  conv_lhs => rw [expand_blocks X]
  simp only [map_sum_channel, Matrix.sum_apply, KrausChannel.tensor_map, Matrix.kronecker_apply,
    copyBasis_map, Matrix.diagonal_apply]
  by_cases h : j = k
  · subst k
    simp [Matrix.single_apply, ite_and]
  · simp [h]

variable [Nonempty I]

omit [DecidableEq K] in
theorem entropy_copyPartner (N : KrausChannel I O K) (ρ : DensityMatrix (I × J)) :
    ((N.tensor (copyBasis J)).output ρ).vonNeumann =
      shannon (outcome ρ) + ∑ j, outcome ρ j * (N.output (given ρ j)).vonNeumann := by
  rw [← DensityMatrix.reindex_entropy _ (Equiv.prodComm O J)]
  apply FlagEntropy.entropy_of_flags (outcome ρ) (outcome_nonneg ρ) (outcome_sum ρ)
    (fun j => N.output (given ρ j))
  · intro j a b
    change (N.tensor (copyBasis J)).map ρ.matrix (a,j) (b,j) =
      (outcome ρ j : ℂ) * N.map (given ρ j).matrix a b
    have h : ρ.matrix.submatrix (fun i => (i,j)) (fun i => (i,j)) =
        (outcome ρ j : ℂ) • (given ρ j).matrix := by
      apply Matrix.ext
      exact fun i i' => (outcome_given ρ j i i').symm
    rw [copy_entry, if_pos rfl, h, KrausChannel.map_smul, Matrix.smul_apply, smul_eq_mul]
  · intro j k hj a b
    change (N.tensor (copyBasis J)).map ρ.matrix (a,j) (b,k) = 0
    rw [copy_entry, if_neg hj]

/-- Copying one basis register averages coherent information over the outcomes. -/
theorem coherent_copyPartner (N : KrausChannel I O K) (ρ : DensityMatrix (I × J)) :
    coherent (N.tensor (copyBasis J)) ρ = ∑ j, outcome ρ j * coherent N (given ρ j) := by
  have hc : (N.tensor (copyBasis J)).complementary.output ρ =
      (N.complementary.tensor (copyBasis J)).output ρ := by
    apply DensityMatrix.ext
    rw [KrausChannel.output_matrix, KrausChannel.output_matrix,
      KrausChannel.complementary_tensor_map, copyBasis_complement]
  rw [coherent, hc, entropy_copyPartner, entropy_copyPartner, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  simp only [coherent, mul_sub]

omit [Nonempty I] in
theorem outcome_average (e : Signals (I × J)) (j : J) :
    outcome e.average j = ∑ i, e.weight i * outcome (e.state i) j := by
  simp only [outcome, outcomeBlock, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
    Ensemble.average, DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Posterior signal law and states on a positive-probability branch. -/
def givenSignals (e : Signals (I × J)) (j : J) (hj : 0 < outcome e.average j) : Signals I where
  size := e.size
  weight i := e.weight i * outcome (e.state i) j / outcome e.average j
  weight_nonneg i := div_nonneg (mul_nonneg (e.weight_nonneg i) (outcome_nonneg _ _)) hj.le
  weight_sum := by
    rw [← Finset.sum_div, ← outcome_average, div_self hj.ne']
  state i := given (e.state i) j
  state_mem _ := Set.mem_univ _

theorem outcome_weight_givenSignals (e : Signals (I × J)) (j : J) (hj : 0 < outcome e.average j)
    (i : Fin e.size) :
    outcome e.average j * (givenSignals e j hj).weight i = e.weight i * outcome (e.state i) j :=
  mul_div_cancel₀ _ hj.ne'

theorem average_givenSignals (e : Signals (I × J)) (j : J) (hj : 0 < outcome e.average j) :
    (givenSignals e j hj).average = given e.average j := by
  apply DensityMatrix.ext
  apply Matrix.ext
  intro a b
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hj.ne')
  rw [outcome_given]
  simp only [Ensemble.average, DensityMatrix.mixture_matrix, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (outcome e.average j : ℂ) *
    (((givenSignals e j hj).weight i : ℂ) * (given (e.state i) j).matrix a b) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, outcome_weight_givenSignals e j hj i,
    Complex.ofReal_mul, mul_assoc]
  exact congrArg ((e.weight i : ℂ) * ·) (outcome_given (e.state i) j a b)

variable [Nonempty O]

theorem coherent_copyPartner_le (N : KrausChannel I O K) (ρ : DensityMatrix (I × J)) :
    coherent (N.tensor (copyBasis J)) ρ ≤ quantumInfo N := by
  rw [coherent_copyPartner]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (coherent_le_quantumInfo N (given ρ j)) (outcome_nonneg ρ j))
  rwa [← Finset.sum_mul, outcome_sum, one_mul] at h

/-- The contribution of a single classical label to the private difference.
At zero mass every nonnegative joint weight is zero. -/
theorem private_branch_le (N : KrausChannel I O K) (e : Signals (I × J)) (j : J) :
    outcome e.average j * coherent N (given e.average j) -
      (∑ i, e.weight i * outcome (e.state i) j * coherent N (given (e.state i) j)) ≤
        outcome e.average j * privateInfo N := by
  rcases (outcome_nonneg e.average j).eq_or_lt with h | h
  · have hz (i : Fin e.size) : e.weight i * outcome (e.state i) j = 0 := by
      have h₀ (k : Fin e.size) (_ : k ∈ Finset.univ) :
          0 ≤ e.weight k * outcome (e.state k) j :=
        mul_nonneg (e.weight_nonneg k) (outcome_nonneg _ _)
      refine le_antisymm ?_ (h₀ i (Finset.mem_univ _))
      exact (Finset.single_le_sum h₀ (Finset.mem_univ i)).trans_eq
        ((outcome_average e j).symm.trans h.symm)
    simp only [← h, hz, zero_mul, Finset.sum_const_zero, sub_zero, le_refl]
  · have he : privateDifference N (givenSignals e j h) ≤ privateInfo N :=
      le_csSup (private_bdd N) ⟨_, rfl⟩
    rw [privateDifference_eq, average_givenSignals] at he
    have hmul := mul_le_mul_of_nonneg_left he h.le
    rw [mul_sub, Finset.mul_sum] at hmul
    refine le_trans (sub_le_sub le_rfl ?_) hmul
    refine Finset.sum_le_sum fun i _ => ?_
    change outcome e.average j *
      ((givenSignals e j h).weight i * coherent N (given (e.state i) j)) ≤ _
    rw [← mul_assoc, outcome_weight_givenSignals e j h i]

/-- The copied label conditions both the average state and the signal law. -/
theorem privateDifference_copyPartner_le (N : KrausChannel I O K) (e : Signals (I × J)) :
    privateDifference (N.tensor (copyBasis J)) e ≤ privateInfo N := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => private_branch_le N e j
  rw [← Finset.sum_mul, outcome_sum, one_mul, Finset.sum_sub_distrib, Finset.sum_comm] at h
  simp only [privateDifference_eq, coherent_copyPartner, Finset.mul_sum, mul_assoc] at h ⊢
  exact h

/-- A basis-copying partner cannot increase one-use quantum information. -/
theorem quantumInfo_copyPartner_le (N : KrausChannel I O K)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    quantumInfo (N.tensor (copyBasis J)) ≤ quantumInfo N := by
  refine csSup_le ⟨_, maximallyMixed (I × J), rfl⟩ ?_
  rintro _ ⟨ρ, rfl⟩
  exact coherent_copyPartner_le N ρ

/-- A basis-copying partner cannot increase one-use private information. -/
theorem privateInfo_copyPartner_le (N : KrausChannel I O K)
    (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    privateInfo (N.tensor (copyBasis J)) ≤ privateInfo N := by
  refine csSup_le ⟨_, spectralSignals (maximallyMixed (I × J)), rfl⟩ ?_
  rintro _ ⟨e, rfl⟩
  exact privateDifference_copyPartner_le N e

end CapacityPositivity
end
end

/- Positivity.AdditiveAux -/
section
/-!
# One-use additivity of the flagged auxiliary channel

Move the common flag outside the tensor product. For each input, the two
information differences are expectations over the flag. Bounding each
branch by its optimum gives the upper bounds. Product inputs and product
ensembles give the reverse inequalities.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels StateEnsembles

variable {I O K J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

private def moveFlag (X F Y : Type) : X × (F × Y) ≃ F × (X × Y) where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun y := (y.2.1, y.1, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

section Flag

variable {F B E : Type} [Fintype F] [DecidableEq F] [Fintype B] [Fintype E]

/-- Tensoring a partner with a publicly flagged channel only changes
the order of the registers in each output. -/
def tensorFlagRelabel (N : KrausChannel I O K) (p : FlagLaw F) (T : F → KrausChannel J B E) :
    Relabel (N.tensor (flagged p T)) (flagged p (fun f => N.tensor (T f))) where
  input := Equiv.refl _
  output := moveFlag _ _ _
  env := moveFlag _ _ _
  eq := by
    rintro ⟨k,f,e⟩ ⟨o,g,b⟩ ⟨i,j⟩
    change N.kraus k o i * (flagged p T).kraus (f,e) (g,b) j =
      (flagged p (fun r => N.tensor (T r))).kraus (f,k,e) (g,o,b) (i,j)
    rw [flagged_kraus, flagged_kraus]
    simp only [KrausChannel.tensor, Matrix.kronecker_apply]
    split <;> ring

variable [Nonempty I] [DecidableEq B] [Nonempty B] [DecidableEq E]

theorem quantumInfo_flagged_le (p : FlagLaw F) (T : F → KrausChannel I B E) :
    quantumInfo (flagged p T) ≤ ∑ f, p.weight f * quantumInfo (T f) := by
  refine csSup_le ⟨_, maximallyMixed I, rfl⟩ ?_
  rintro _ ⟨ρ, rfl⟩
  rw [coherent_public]
  exact Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (coherent_le_quantumInfo _ ρ) (p.nonneg f)

theorem privateInfo_flagged_le (p : FlagLaw F) (T : F → KrausChannel I B E) :
    privateInfo (flagged p T) ≤ ∑ f, p.weight f * privateInfo (T f) := by
  refine csSup_le ⟨_, spectralSignals (maximallyMixed I), rfl⟩ ?_
  rintro _ ⟨e, rfl⟩
  rw [private_public]
  exact Finset.sum_le_sum fun f _ =>
    mul_le_mul_of_nonneg_left (le_csSup (private_bdd (T f)) ⟨e, rfl⟩) (p.nonneg f)

end Flag

variable [Nonempty I] [Nonempty O] [Nonempty J]

/-- The auxiliary factor adds exactly its own quantum information. -/
theorem quantum_additive_aux (N : KrausChannel I O K) (u : J) (a : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    quantumInfo (N.tensor (auxiliary u a ha)) = quantumInfo N + quantumInfo (auxiliary u a ha) := by
  refine le_antisymm ?_ (quantum_tensor N _)
  rw [(auxiliary_optima u a ha).1, auxiliary, (tensorFlagRelabel _ _ _).quantum_eq]
  refine (quantumInfo_flagged_le _ _).trans ?_
  simp only [Fintype.sum_bool, binaryFlag, Bool.false_eq_true, if_false, if_true]
  have hs := mul_le_mul_of_nonneg_left (quantumInfo_send_upper N u) ha.1
  have hc := mul_le_mul_of_nonneg_left (quantumInfo_copyPartner_le N J) (sub_nonneg.mpr ha.2)
  linarith only [hs, hc]

/-- The coherent-information lower bound for the noiseless branch gives
the corresponding private-information identity. -/
theorem private_additive_aux (N : KrausChannel I O K) (u : J) (a : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ ρ : DensityMatrix (I × J),
      (∑ j, outcome ρ j * coherent N (given ρ j)) ≤ coherent (N.tensor (sendBasis u)) ρ) :
    privateInfo (N.tensor (auxiliary u a ha)) = privateInfo N + privateInfo (auxiliary u a ha) := by
  refine le_antisymm ?_ (private_tensor N _)
  rw [(auxiliary_optima u a ha).2, auxiliary, (tensorFlagRelabel _ _ _).privateInfo_eq]
  refine (privateInfo_flagged_le _ _).trans ?_
  simp only [Fintype.sum_bool, binaryFlag, Bool.false_eq_true, if_false, if_true]
  have hs := mul_le_mul_of_nonneg_left (privateInfo_send_upper_of_lower N u h) ha.1
  have hc := mul_le_mul_of_nonneg_left (privateInfo_copyPartner_le N J) (sub_nonneg.mpr ha.2)
  linarith only [hs, hc]

end CapacityPositivity
end
end

/- Positivity.ConditionalGram -/
section
/-!
# A conditional entropy inequality for measured purifications

The received system consists of B and a register J. Measuring J splits
the coefficient matrix into rows indexed by j. Conditional entropy on the
purifier F given the environment E is concave in this decomposition.
-/

noncomputable section
namespace CapacityPositivity
open Nonadditivity Entropy FlagEntropy
open scoped Matrix ComplexOrder NNReal

variable {B F E J : Type} [Fintype B] [DecidableEq B] [Fintype F] [DecidableEq F]
    [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]

private theorem gram_conditional (G : Matrix B (F × E) ℂ) (p : ℝ)
    (b : DensityMatrix B) (e : DensityMatrix E) (s : DensityMatrix (F × E))
    (hb : G * Gᴴ = (p : ℂ) • b.matrix)
    (he : ∀ k l, ∑ i, (Gᴴ * G) (i,k) (i,l) = (p : ℂ) * e.matrix l k)
    (hs : (p : ℂ) • s.matrix = Gᴴ * G) :
    p * ((toState s).conditionalEntropy * Real.log 2) =
      p * (b.vonNeumann - e.vonNeumann) := by
  by_cases hp : p = 0
  · simp [hp]
  have hn : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hr : (toState s).marginalB = toState e.conjugate := by
    apply QIT.State.ext
    ext k l : 1
    apply mul_left_cancel₀ hn
    change (p : ℂ) * (∑ i, s.matrix (i,k) (i,l)) = (p : ℂ) * e.matrix l k
    rw [he k l |>.symm, ← hs]
    simp only [Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  have hS : b.vonNeumann = s.vonNeumann := by
    have hl : b.matrix = ((p : ℂ)⁻¹ • G) * Gᴴ := by
      rw [Matrix.smul_mul, hb, inv_smul_smul₀ hn]
    have hr' : s.matrix = Gᴴ * ((p : ℂ)⁻¹ • G) := by
      rw [Matrix.mul_smul, ← hs, inv_smul_smul₀ hn]
    apply DensityMatrix.entropy_eq_of_padded_charpoly b s (Fintype.card (F × E)) (Fintype.card B)
    rw [hl, hr']
    exact Matrix.charpoly_mul_comm' _ _
  rw [QIT.State.conditionalEntropy_eq, hr, sub_mul, toState_entropy, toState_entropy,
    DensityMatrix.conjugate_entropy, hS]

def rowsAt (G : Matrix (B × J) (F × E) ℂ) (j : J) : Matrix B (F × E) ℂ :=
  G.submatrix (fun b => (b,j)) id

theorem measured_gram_le [Nonempty F] [Nonempty E]
    (G : Matrix (B × J) (F × E) ℂ)
    (p : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (b : DensityMatrix (B × J)) (e : DensityMatrix E)
    (bj : J → DensityMatrix B) (ej : J → DensityMatrix E)
    (hb : G * Gᴴ = b.matrix)
    (he : ∀ k l, ∑ i, (Gᴴ * G) (i,k) (i,l) = e.matrix l k)
    (hbj : ∀ j, rowsAt G j * (rowsAt G j)ᴴ = (p j : ℂ) • (bj j).matrix)
    (hej : ∀ j k l, ∑ i, ((rowsAt G j)ᴴ * rowsAt G j) (i,k) (i,l) =
      (p j : ℂ) * (ej j).matrix l k) :
    (∑ j, p j * ((bj j).vonNeumann - (ej j).vonNeumann)) ≤ b.vonNeumann - e.vonNeumann := by
  let w (j : J) : ℝ≥0 := ⟨p j, hp j⟩
  have hw : ∑ j, w j = 1 := by
    apply Subtype.ext
    change ((∑ j, w j : ℝ≥0) : ℝ) = 1
    rw [NNReal.coe_sum]
    exact hs
  let s (j : J) := normalizePositive _ (Matrix.posSemidef_conjTranspose_mul_self (rowsAt G j))
  have hj (j : J) : (p j : ℂ) • (s j).matrix = (rowsAt G j)ᴴ * rowsAt G j := by
    have ht : ((rowsAt G j)ᴴ * rowsAt G j).trace.re = p j := by
      rw [Matrix.trace_mul_comm, hbj, Matrix.trace_smul, (bj j).normalized,
        smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [← ht]
    exact trace_smul_normalizePositive _ _
  let a := bipartiteRight G (by rw [hb, b.normalized])
  let D : QIT.Ensemble J (F × E) := ⟨w, hw, fun j => toState (s j)⟩
  have hav : D.averageState = toState a := by
    apply QIT.State.ext
    rw [QIT.Ensemble.averageState_matrix]
    change (∑ j, (p j : ℂ) • (s j).matrix) = Gᴴ * G
    simp_rw [hj]
    ext u v : 1
    rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowsAt, Matrix.submatrix_apply, id_eq]
  have hc := mul_le_mul_of_nonneg_right (QIT.State.conditionalEntropy_concave D)
    (Real.log_pos one_lt_two).le
  rw [hav, Finset.sum_mul] at hc
  have hmean := gram_conditional G 1 b e a (by rw [hb, Complex.ofReal_one, one_smul])
    (by simpa only [Complex.ofReal_one, one_mul] using he)
    (by rw [Complex.ofReal_one, one_smul]; rfl)
  simp only [one_mul] at hmean
  rw [← hmean]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hc
  rw [mul_assoc]
  exact (gram_conditional _ _ _ _ _ (hbj j) (hej j) (hj j)).symm

end CapacityPositivity
end
end

/- Positivity.SendLower -/
section
/-!
# Measuring a transmitted register

Take a square root of the joint input to introduce purifying columns.
The columns of the resulting Stinespring matrix are indexed by this
purifier and the environment. Restricting its rows to one received
basis label recovers the two weighted outputs for that conditional
input. Concavity of conditional entropy then bounds the weighted sum.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels FlagEntropy
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I O K J : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

omit [DecidableEq O] [DecidableEq K] [Nonempty J] in
private theorem branch_block (N : KrausChannel I O K) (ρ : DensityMatrix (I × J))
    (j : J) (k l : K) (b c : O) :
    let M := dataChannel N.complementary J
    (M.kraus k * ρ.matrix * (M.kraus l)ᴴ) (b,j) (c,j) =
      (outcome ρ j : ℂ) * (N.kraus k * (given ρ j).matrix * (N.kraus l)ᴴ) b c := by
  have h : (outcome ρ j : ℂ) • (given ρ j).matrix = outcomeBlock ρ j :=
    Matrix.ext (outcome_given ρ j)
  change ((N.kraus k ⊗ₖ (1 : Matrix J J ℂ)) * ρ.matrix *
    (N.kraus l ⊗ₖ (1 : Matrix J J ℂ))ᴴ) (b,j) (c,j) =
      ((outcome ρ j : ℂ) • (N.kraus k * (given ρ j).matrix * (N.kraus l)ᴴ)) b c
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, h]
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, outcomeBlock, apply_ite (starRingEnd ℂ)]

theorem coherent_send_lower (N : KrausChannel I O K) (u : J) (ρ : DensityMatrix (I × J)) :
    (∑ j, outcome ρ j * coherent N (given ρ j)) ≤ coherent (N.tensor (sendBasis u)) ρ := by
  let M := dataChannel N.complementary J
  have eq : ∀ X, (N.tensor (sendBasis u)).map X = M.map X := by
    apply Channel.map_eq_of_units
    rintro ⟨i,j⟩ ⟨i',j'⟩
    dsimp only [M]
    rw [dataChannel_map, ← mul_one (1 : ℂ), ← Matrix.single_kronecker_single,
      KrausChannel.tensor_map, KrausChannel.tensor_map, sendBasis_map, KrausChannel.identity_map]
    rfl
  have ho : (N.tensor (sendBasis u)).output ρ = M.output ρ := DensityMatrix.ext (eq _)
  rw [coherent, ho, complement_entropy_eq _ _ eq]
  have : Nonempty K := by
    by_contra h
    let _ : IsEmpty K := not_nonempty_iff.mp h
    have hk := (M.complementary.output ρ).normalized
    simp [Matrix.trace] at hk
  let W := CFC.sqrt ρ.matrix
  have hs : Wᴴ = W :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ.matrix)).isHermitian.eq
  have hw : W * Wᴴ = ρ.matrix := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self ρ.matrix ρ.positive.nonneg
  let G : Matrix (O × J) ((I × J) × K) ℂ :=
    Matrix.of fun p z => (M.kraus z.2 * W) p z.1
  have elem (p q : O × J) (k l : K) :
      ∑ f, G p (f,k) * star (G q (f,l)) = (M.kraus k * ρ.matrix * (M.kraus l)ᴴ) p q := by
    rw [← hw, ← Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul]
    simp only [G, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply measured_gram_le G (outcome ρ) (outcome_nonneg ρ) (outcome_sum ρ)
    (M.output ρ) (M.complementary.output ρ) (fun j => N.output (given ρ j))
    (fun j => N.complementary.output (given ρ j))
  · ext p q : 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
      KrausChannel.output_matrix, KrausChannel.map, Matrix.sum_apply]
    simp only [Matrix.conjTranspose_apply, elem]
  · intro k l
    rw [KrausChannel.output_matrix, KrausChannel.complementary_map_entry,
      Matrix.trace]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [mul_comm (star _) _, elem]
    rfl
  · intro j
    ext b c : 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.smul_apply,
      KrausChannel.output_matrix, KrausChannel.map, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, rowsAt, Matrix.submatrix_apply, id_eq, elem]
    exact branch_block N ρ j k k b c
  · intro j k l
    rw [KrausChannel.output_matrix, KrausChannel.complementary_map_entry,
      Matrix.trace, Finset.mul_sum]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowsAt, Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [mul_comm (star _) _, elem]
    exact branch_block N ρ j l k b b

theorem privateInfo_send_upper [Nonempty O] (N : KrausChannel I O K) (u : J) :
    privateInfo (N.tensor (sendBasis u)) ≤ privateInfo N + Real.log (Fintype.card J) :=
  privateInfo_send_upper_of_lower N u (coherent_send_lower N u)

end CapacityPositivity
end
end

/- Positivity.RationalRate -/
section
/-!
# Rational thresholds for a single use

The receiver and environment each have a public flag and a d-dimensional
register. The branch amplitudes need not be rational, but every entry of
the Choi table is rational, including at transmission probability 0 or 1.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel Noncomputability.Sharing
open Nonadditivity Entropy Channels RegularizedHolevo

variable {d : ℕ} (hd : 0 < d) (p : ℚ) (hp : (p : ℝ) ∈ Set.Icc (0:ℝ) 1)

def rateChannel : Channel where
  input := d
  output := Fintype.card (Bool × Fin d)
  env := Fintype.card (Bool × Fin d)
  input_pos := hd
  output_pos := by
    let _ : NeZero d := ⟨hd.ne'⟩
    exact Fintype.card_pos
  kraus := ((auxiliary (⟨0,hd⟩ : Fin d) p hp).reindex (Equiv.refl _)
    (Fintype.equivFin _)).reindexKraus (Fintype.equivFin _)

private def rateRelabel :
    Relabel (rateChannel hd p hp).kraus (auxiliary (⟨0,hd⟩ : Fin d) p hp) where
  input := Equiv.refl (Fin d)
  output := (Fintype.equivFin (Bool × Fin d)).symm
  env := (Fintype.equivFin (Bool × Fin d)).symm
  eq _ _ _ := rfl

private theorem rational_entry (i j : Fin d) (x y : Bool × Fin d) :
    ∃ z : ℚ, (auxiliary (⟨0,hd⟩ : Fin d) p hp).map (Matrix.single i j 1) x y = (z : ℂ) := by
  obtain ⟨f,b⟩ := x
  obtain ⟨g,c⟩ := y
  rw [auxiliary, flagged_entry]
  by_cases h : f = g
  · subst g
    rw [if_pos rfl]
    cases f
    · refine ⟨if b = c ∧ i = b ∧ j = b then 1 - p else 0, ?_⟩
      simp only [binaryFlag, Bool.false_eq_true, if_false, copyBasis_map, Matrix.diagonal_apply,
        Matrix.single_apply]
      split_ifs <;> first | contradiction | simp_all
    · refine ⟨if i = b ∧ j = c then p else 0, ?_⟩
      simp only [binaryFlag, if_true, sendBasis_map, Matrix.single_apply]
      split_ifs <;> simp
  · exact ⟨0, by rw [if_neg h, Rat.cast_zero]⟩

theorem rateChannel_rational : (rateChannel hd p hp).realRationalChoi := by
  intro i j x y
  let N := auxiliary (⟨0,hd⟩ : Fin d) p hp
  let e := Fintype.equivFin (Bool × Fin d)
  change ∃ z : ℚ, ((N.reindex (Equiv.refl _) e).reindexKraus e).map
    (Matrix.single i j 1) x y = (z : ℂ)
  have he (X : Matrix (Fin d) (Fin d) ℂ) :
      (N.reindex (Equiv.refl _) e).map X = Matrix.reindex e e (N.map X) :=
    N.reindex_map (Equiv.refl _) e X
  simp only [KrausChannel.reindexKraus_map, he, Matrix.reindex_apply]
  exact rational_entry hd p hp i j (e.symm x) (e.symm y)

theorem rateChannel_one :
    (rateChannel hd p hp).q 0 = (p : ℝ) * Real.log d / Real.log 2 ∧
    (rateChannel hd p hp).p 0 = (p : ℝ) * Real.log d / Real.log 2 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  let _ : NeZero (rateChannel hd p hp).input := ⟨(rateChannel hd p hp).input_pos.ne'⟩
  let _ : NeZero (rateChannel hd p hp).output := ⟨(rateChannel hd p hp).output_pos.ne'⟩
  have h := auxiliary_optima (⟨0,hd⟩ : Fin d) p hp
  have e := rateRelabel hd p hp
  change quantumInfo (rateChannel hd p hp).kraus / Real.log 2 / (↑(0 + 1 : ℕ) : ℝ) = _ ∧
    privateInfo (rateChannel hd p hp).kraus / Real.log 2 / (↑(0 + 1 : ℕ) : ℝ) = _
  rw [e.quantum_eq, e.privateInfo_eq, h.1, h.2, Fintype.card_fin]
  simp

/-- For every nonnegative rational r there is an exact rational description
of an auxiliary channel with both first-block rates equal to r. -/
theorem exists_rational_rate (r : ℚ) (hr : 0 ≤ r) :
    ∃ (s : MatrixCode) (T : Channel), Encodes s T ∧ T.q 0 = (r : ℝ) ∧ T.p 0 = (r : ℝ) := by
  let a := max 1 ⌈r⌉₊
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq : (0:ℚ) < a := by exact_mod_cast ha
  have hle : r ≤ (a : ℚ) := (Nat.le_ceil r).trans (Nat.cast_le.mpr (le_max_right _ _))
  let b := r / (a : ℚ)
  have hb : (b : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · exact_mod_cast (div_nonneg hr hq.le)
    · exact_mod_cast ((div_le_one hq).mpr hle)
  have hd : 0 < 2 ^ a := pow_pos (by decide) _
  obtain ⟨s, he⟩ := (realRationalChoi_iff _).mp (rateChannel_rational hd b hb)
  have rate : (b : ℝ) * Real.log (↑(2 ^ a : ℕ) : ℝ) / Real.log 2 = (r : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hl := Scalar.log_two_pos
    simp only [b, Rat.cast_div, Rat.cast_natCast]
    field_simp
  obtain ⟨q0, p0⟩ := rateChannel_one hd b hb
  exact ⟨s, _, he, q0.trans rate, p0.trans rate⟩

end CapacityPositivity
end
end

/- Positivity.Blocks -/
section
/-!
# Strict capacity witnesses on finite blocks

Section I of positivity.tex. Block index n represents n + 1 uses. The rate is
in bits per use, whereas the two objective functions use natural logarithms.
-/

noncomputable section
namespace CapacityPositivity

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo

private theorem lt_sup_range {α : Type} (f : α → ℝ) (a : α) (r : ℝ)
    (hb : ∀ i, f i ≤ sSup (Set.range f)) :
    r < sSup (Set.range f) ↔ ∃ i, r < f i := by
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    refine csSup_le ⟨_, a, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    exact hn i
  · rintro ⟨i, hi⟩
    exact hi.trans_le (hb i)

variable (T : Channel) (n : ℕ) (r : ℝ)

/-- The quantum test uses a density matrix on the entire tensor power. -/
theorem lt_q_iff :
    r < T.q n ↔ ∃ ρ, r * (↑(n + 1 : ℕ) : ℝ) * Real.log 2 <
      coherent (positiveTensorPower T.kraus n) ρ := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  rw [q, lt_div_iff₀ (by positivity), lt_div_iff₀ Scalar.log_two_pos]
  exact lt_sup_range _ (maximallyMixed _) _ (coherent_le_quantumInfo _)

/-- The private test allows any finite ensemble, including mixed signals. -/
theorem lt_p_iff :
    r < T.p n ↔ ∃ e, r * (↑(n + 1 : ℕ) : ℝ) * Real.log 2 <
      privateDifference (positiveTensorPower T.kraus n) e := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  rw [p, lt_div_iff₀ (by positivity), lt_div_iff₀ Scalar.log_two_pos]
  exact lt_sup_range _ (spectralSignals (maximallyMixed _)) _
    (fun e => le_csSup (private_bdd _) ⟨e, rfl⟩)

theorem lt_Q_iff :
    r < T.Q ↔ ∃ n ρ, r * (↑(n + 1 : ℕ) : ℝ) * Real.log 2 <
      coherent (positiveTensorPower T.kraus n) ρ :=
  (lt_sup_range T.q 0 r T.q_le_Q).trans (exists_congr fun i => lt_q_iff T i r)

theorem lt_P_iff :
    r < T.P ↔ ∃ n e, r * (↑(n + 1 : ℕ) : ℝ) * Real.log 2 <
      privateDifference (positiveTensorPower T.kraus n) e :=
  (lt_sup_range T.p 0 r T.p_le_P).trans (exists_congr fun i => lt_p_iff T i r)

/-- A single positive block gives both strict lower bounds. -/
theorem simultaneous_positive_iff :
    (0 < T.Q ∧ T.Q ≤ T.P) ↔
      ∃ n ρ, 0 < coherent (positiveTensorPower T.kraus n) ρ := by
  simp only [and_iff_left T.Q_le_P, lt_Q_iff, zero_mul]

/-- All private differences being nonpositive gives both zero capacities. -/
theorem simultaneous_zero_iff :
    (T.P = 0 ∧ T.Q = 0) ↔
      ∀ n e, privateDifference (positiveTensorPower T.kraus n) e ≤ 0 := by
  have h : 0 ≤ T.Q := (T.q_nonneg 0).trans (T.q_le_Q 0)
  have hs : (T.P = 0 ∧ T.Q = 0) ↔ ¬ 0 < T.P := by
    rw [not_lt]
    exact ⟨fun hp => hp.1.le, fun hp =>
      ⟨le_antisymm hp (h.trans T.Q_le_P), le_antisymm (T.Q_le_P.trans hp) h⟩⟩
  simp only [hs, lt_P_iff, zero_mul, not_exists, not_lt]

end CapacityPositivity
end
end


