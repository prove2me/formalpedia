-- Prove2me | Definitions.hex_4d.hex_e1.Def_SQChunk030
-- name    : SQChunk030
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:07:40.678285+00:00
-- url     : https://prove2.me/theorems/4de1be86-5a0f-5605-9c39-282a89048377
-- title:
--   Squareexp chunk 30
-- statement:
--   Chunk 30 of squareexp definition chain after SQChunk029. Predecessor SQChunk029 job b736eae5 PUBLISHED theorem 4112240d-d43b-5ad3-852c-20dff20f6b53 this run (harvest-run104-job-b736eae5.json asserted; posted run103 PENDING); chunk_30.metadata STAGED-READY sandbox lake build OK sha==gate FULL64; L1 import Definitions.Def_SQChunk022, L3 ..029; 0 bans incl comments; stripped name SQChunk030.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_30.lean (gate run104).

import Definitions.hex_d9.hex_d4.Def_SQChunk022
import Definitions.hex_68.hex_d7.Def_SQChunk024
import Definitions.hex_41.hex_12.Def_SQChunk029
import Mathlib.Data.NNReal.Defs
import Mathlib.Tactic.Choose

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.PolynomialFiltrationFamily -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# The finite-degree determinant family

The constant coefficient is the two-branch graded tensor.  Every nonzero
evaluation is an actual restriction of the original convolution tensor times
the two-dimensional pairing.  These explicit data, rather than continuity of
an arbitrary tensor character, are the inputs to finite interpolation.
-/

noncomputable section
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper

theorem determinantAdapted_mem_restrictionOrbit (a b : ℕ) :
    determinantAdaptedTensor a b ∈ LocalTensor.orbit
      (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
  have hd : doubledPolynomialTensor a b ∈ LocalTensor.orbit
      (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
    rw [← doubledPolynomialTensor_product, Tensor.pullback_eq_restrict]
    exact ⟨_, _, _, rfl⟩
  have h := LocalTensor.restrict_mem hd
    (fun i' i : Fin (a + 1) => if i = i' then (1 : O) else 0)
    (determinantInputMap b) (determinantOutputMap a b)
  have he : Tensor.restrict
      (fun i' i : Fin (a + 1) => if i = i' then (1 : O) else 0)
      (determinantInputMap b) (determinantOutputMap a b)
      (doubledPolynomialTensor a b) = determinantAdaptedTensor a b :=
    determinant_basis_change a b
  rwa [he] at h

/-- Coefficients are constant or linear in the degeneration parameter. -/
def determinantPolynomialFamily (a b : ℕ) :
    Tensor (Polynomial O) (Fin (a + 1)) (Fin (b + 3) ⊕ Fin (b + 1))
      (Fin (a + b + 3) ⊕ Fin (a + b + 1)) :=
  weightedPolynomial (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)

theorem determinantPolynomialFamily_coeff_zero (a b : ℕ) :
    (fun i y z => (determinantPolynomialFamily a b i y z).coeff 0) =
      determinantGradedTensor a b := by
  funext i y z
  rw [determinantPolynomialFamily, weightedPolynomial_coeff_zero
    (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)
    (determinant_supported_weight a b)]
  exact congrFun (congrFun (congrFun (determinant_weightedLimit a b) i) y) z

theorem determinantPolynomialFamily_degree_le (a b : ℕ)
    (i : Fin (a + 1)) (y : Fin (b + 3) ⊕ Fin (b + 1))
    (z : Fin (a + b + 3) ⊕ Fin (a + b + 1)) :
    (determinantPolynomialFamily a b i y z).degree ≤ (1 : ℕ) := by
  apply weightedPolynomial_degree_le
  intro i' y' z' hc
  cases y' <;> cases z' <;>
    simp_all [determinantAdaptedTensor, determinantInputWeight, determinantOutputWeight]

theorem determinantPolynomialFamily_eval_mem_restrictionOrbit (a b : ℕ)
    {t : O} (ht : IsUnit t) :
    (fun i y z => (determinantPolynomialFamily a b i y z).eval t) ∈
      LocalTensor.orbit
        (Tensor.product (polynomialTensor (a + 1) (b + 2)) binaryDotTensor) := by
  have h := weightedPolynomial_eval_mem_restrictionOrbit
    (determinantAdaptedTensor a b) (fun _ => 0)
    (determinantInputWeight b) (determinantOutputWeight a b)
    (determinant_supported_weight a b) ht
  exact restrictionOrbit_trans (determinantAdapted_mem_restrictionOrbit a b) h

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.PolynomialSectorFamily -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# The polynomial witness for the three-sector degeneration

Every coefficient has degree at most one.  Its constant coefficient is the
entire shared-first-input sector assembly.  At each nonzero parameter the
evaluated tensor is an actual restriction of the original polynomial tensor.
These explicit facts support interpolation without assuming that an arbitrary
tensor character preserves topological limits.
-/

noncomputable section

open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-- The same family as the diagonal degeneration, expressed in the complete
sector bases on the last two legs.  The first input is unchanged. -/
def triplingPolynomialFamily (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) :
    Tensor (Polynomial O) (Fin a) (TriplingY a h) (TriplingZ a h) :=
  Tensor.pullback id (triplingYEquiv a h ha hh) (triplingZEquiv a h ha hh)
    (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val))

private theorem tripling_source_weights_nonneg (a h : ℕ) (ha : 1 ≤ a)
    (x : Fin a) (y : Fin (triplingWidth a h))
    (z : Fin (a + triplingWidth a h - 1))
    (hc : polynomialTensor a (triplingWidth a h) x y z ≠ 0) :
    0 ≤ (0 : ℤ) + triplingYWeight a h y.val + triplingZWeight a h z.val := by
  have hs : x.val + y.val = z.val := by
    by_contra hn
    exact hc (by simp [polynomialTensor, hn])
  simpa using tripling_weight_nonneg ha x.isLt hs

private theorem tripling_weights_toNat_le_one (a h y z : ℕ) :
    ((0 : ℤ) + triplingYWeight a h y + triplingZWeight a h z).toNat ≤ 1 := by
  unfold triplingYWeight triplingZWeight
  split_ifs <;> decide

/-- The constant coefficient retains all three branches, including their
vanishing cross-sector coefficients, in one shared first-input basis. -/
theorem triplingPolynomialFamily_coeff_zero (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (x : Fin a) (y : TriplingY a h) (z : TriplingZ a h) :
    (triplingPolynomialFamily a h ha hh x y z).coeff 0 = triplingSectorTensor a h x y z := by
  change (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val) x
      (triplingYEquiv a h ha hh y) (triplingZEquiv a h ha hh z)).coeff 0 = _
  rw [weightedPolynomial_coeff_zero _ _ _ _ (tripling_source_weights_nonneg a h ha)]
  exact congrFun (congrFun (congrFun (triplingGraded_sector_assembly a h ha hh) x) y) z

/-- There is no growing or unspecified approximation degree: every coordinate
of this explicit family has degree at most one. -/
theorem triplingPolynomialFamily_degree_le (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (x : Fin a) (y : TriplingY a h) (z : TriplingZ a h) :
    (triplingPolynomialFamily a h ha hh x y z).degree ≤ (1 : ℕ) := by
  exact weightedPolynomial_degree_le (polynomialTensor a (triplingWidth a h))
    (fun _ => 0) (fun y => triplingYWeight a h y.val)
    (fun z => triplingZWeight a h z.val) (D := 1)
    (fun _ y z _ => tripling_weights_toNat_le_one a h y.val z.val)
    x (triplingYEquiv a h ha hh y) (triplingZEquiv a h ha hh z)

/-- Every nonzero evaluation is an exact restriction of the original source
tensor. The sector reindexing is one fixed pair of local maps, with identity
on the common first input, after the diagonal maps. -/
theorem triplingPolynomialFamily_eval_mem_restrictionOrbit
    (a h : ℕ) (ha : 1 ≤ a) (hh : 1 ≤ h) {t : O} (ht : IsUnit t) :
    (fun x y z => (triplingPolynomialFamily a h ha hh x y z).eval t) ∈
      LocalTensor.orbit (polynomialTensor a (triplingWidth a h)) := by
  classical
  let E : Tensor O (Fin a) (Fin (triplingWidth a h))
      (Fin (a + triplingWidth a h - 1)) :=
    fun x y z => (weightedPolynomial (polynomialTensor a (triplingWidth a h))
      (fun _ => 0) (fun y => triplingYWeight a h y.val)
      (fun z => triplingZWeight a h z.val) x y z).eval t
  have hE : E ∈ LocalTensor.orbit (polynomialTensor a (triplingWidth a h)) :=
    weightedPolynomial_eval_mem_restrictionOrbit _ _ _ _
      (tripling_source_weights_nonneg a h ha) ht
  have hr := LocalTensor.restrict_mem hE
    (fun (x' x : Fin a) => if x = x' then (1 : O) else 0)
    (fun (y' : TriplingY a h) (y : Fin (triplingWidth a h)) =>
      if y = triplingYEquiv a h ha hh y' then (1 : O) else 0)
    (fun (z' : TriplingZ a h) (z : Fin (a + triplingWidth a h - 1)) =>
      if z = triplingZEquiv a h ha hh z' then (1 : O) else 0)
  have hp : Tensor.pullback (id : Fin a → Fin a)
      (triplingYEquiv a h ha hh) (triplingZEquiv a h ha hh) E =
      (fun x y z => (triplingPolynomialFamily a h ha hh x y z).eval t) := rfl
  rw [Tensor.pullback_eq_restrict] at hp
  simp only [id_eq] at hp
  rw [hp] at hr
  exact hr

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.SeparationInterpolation -/
open OAI.LinearAlgebra.MatrixExponent.Integral

/-!
# Polynomial coefficient extraction by actual restrictions

Every coefficient of a bounded polynomial tensor is a linear combination of
evaluations at common interpolation nodes. If those evaluations are local
restrictions of one source tensor, the coefficient is a restriction of the
full direct sum of that many source copies. Applying this to tensor powers
gives the linear interpolation overhead required by restriction-monotone
characters. No continuity of a character on a Euclidean closure is assumed.
-/

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Separation

section RestrictionAlgebra

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Independent maps on each full source copy may have the same target. The
result is the sum of their restricted tensors, with no cross-copy terms. -/
theorem restrict_directSum_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → Tensor O X Y Z)
    (a : ι → U → X → O) (b : ι → V → Y → O) (c : ι → W → Z → O) :
    Tensor.restrict (fun u x => a x.1 u x.2)
      (fun v y => b y.1 v y.2) (fun w z => c z.1 w z.2)
      (Tensor.directSum T) =
      fun u v w => ∑ i, Tensor.restrict (a i) (b i) (c i) (T i) u v w := by
  classical
  funext u v w
  simp [Tensor.restrict, Tensor.directSum, Fintype.sum_prod_type,
    ite_and, mul_ite]

/-- Scaling one local map scales the whole restricted coefficient tensor. -/
theorem restrict_scale_first (T : Tensor O X Y Z)
    (a : U → X → O) (b : V → Y → O) (c : W → Z → O) (s : O) :
    Tensor.restrict (fun u x => s * a u x) b c T =
      fun u v w => s * Tensor.restrict a b c T u v w := by
  funext u v w
  simp only [Tensor.restrict, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- Tensor products of the local maps give a local restriction of every power.
Every input coordinate in every position is summed independently. -/
theorem restrict_power (T : Tensor O X Y Z)
    (a : U → X → O) (b : V → Y → O) (c : W → Z → O) (j : ℕ) :
    Tensor.restrict
      (fun u x => ∏ i, a (u i) (x i))
      (fun v y => ∏ i, b (v i) (y i))
      (fun w z => ∏ i, c (w i) (z i)) (Tensor.power T j) =
      Tensor.power (Tensor.restrict a b c T) j := by
  funext u v w
  simp only [Tensor.restrict, Tensor.power, Fintype.prod_sum,
    Finset.prod_mul_distrib]

theorem power_mem_restrictionOrbit {T : Tensor O X Y Z}
    {S : Tensor O U V W} (h : S ∈ LocalTensor.orbit T) (j : ℕ) :
    Tensor.power S j ∈ LocalTensor.orbit (Tensor.power T j) := by
  rcases h with ⟨a, b, c, rfl⟩
  exact ⟨(fun u x => ∏ i, a (u i) (x i)),
    (fun v y => ∏ i, b (v i) (y i)),
    (fun w z => ∏ i, c (w i) (z i)), (restrict_power T a b c j).symm⟩

end RestrictionAlgebra

section Interpolation

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Interpolation at any common family of distinct nonzero nodes turns actual
restriction witnesses for the evaluations into one restriction witness for the
coefficient. The full number of source copies is charged explicitly. -/
theorem polynomial_coeff_mem_restrictionOrbit {n : ℕ}
    (T : Tensor O X Y Z) (P : Tensor (Polynomial O) U V W)
    (nodes : (Fin n) → O) (hinj : IsUnit (Matrix.vandermonde nodes).det)
    (hnonzero : ∀ i, IsUnit (nodes i))
    (heval : ∀ t : O, IsUnit t →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T)
    (hdegree : ∀ u v w, (P u v w).degree < Fintype.card (Fin n)) (d : ℕ) :
    (fun u v w => (P u v w).coeff d) ∈
      LocalTensor.orbit (Tensor.directSum (fun _ : (Fin n) => T)) := by
  classical
  have hex : ∀ i : (Fin n), ∃ (a : U → X → O) (b : V → Y → O)
      (c : W → Z → O),
      (fun u v w => (P u v w).eval (nodes i)) = Tensor.restrict a b c T := by
    intro i
    exact heval (nodes i) (hnonzero i)
  choose a b c hrestriction using hex
  let weight : (Fin n) → O := fun i => Integral.weight nodes i d
  refine ⟨(fun u x => weight x.1 * a x.1 u x.2),
    (fun v y => b y.1 v y.2), (fun w z => c z.1 w z.2), ?_⟩
  rw [restrict_directSum_sum (fun _ : (Fin n) => T) (fun i u x => weight i * a i u x) b c]
  funext u v w
  rw [Integral.interpolate nodes hinj _ d (hdegree u v w)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [restrict_scale_first]
  have h := congrFun (congrFun (congrFun (hrestriction i) u) v) w
  dsimp [weight]
  rw [h]
  ring

theorem polynomial_power_constant (P : Tensor (Polynomial O) U V W) (j : ℕ) :
    (fun u v w => (Tensor.power P j u v w).coeff 0) =
      Tensor.power (fun u v w => (P u v w).coeff 0) j := by
  funext u v w
  simp only [Tensor.power, Polynomial.coeff_zero_prod]

theorem polynomial_power_eval (P : Tensor (Polynomial O) U V W) (j : ℕ) (t : O) :
    (fun u v w => (Tensor.power P j u v w).eval t) =
      Tensor.power (fun u v w => (P u v w).eval t) j := by
  funext u v w
  simp only [Tensor.power, Polynomial.eval_prod]

theorem polynomial_power_degree (P : Tensor (Polynomial O) U V W) (K j : ℕ)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (u : Fin j → U) (v : Fin j → V) (w : Fin j → W) :
    (Tensor.power P j u v w).degree ≤ K * j := by
  apply Polynomial.degree_le_of_natDegree_le
  calc
    (Tensor.power P j u v w).natDegree ≤
        ∑ i, (P (u i) (v i) (w i)).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin j, K := by
      apply Finset.sum_le_sum
      intro i hi
      exact Polynomial.natDegree_le_of_degree_le (hdegree (u i) (v i) (w i))
    _ = K * j := by simp [Nat.mul_comm]

/-- The finite interpolation bound before applying any character. For every
power `j`, exactly `K*j+1` copies of the power of the original source suffice.
The infinite field supplies distinct nonzero nodes. -/
theorem polynomial_power_mem_restrictionOrbit
    (T : Tensor O X Y Z) (D : Tensor O U V W)
    (P : Tensor (Polynomial O) U V W) (K : ℕ)
    (hconstant : ∀ u v w, (P u v w).coeff 0 = D u v w)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (heval : ∀ t : O, IsUnit t →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T)
    (j : ℕ) :
    Tensor.power D j ∈ LocalTensor.orbit
      (Tensor.directSum (fun _ : Fin (K * j + 1) => Tensor.power T j)) := by
  classical
  obtain ⟨nodes, hinj, hnonzero⟩ := unit_nodes (K * j + 1)
  have hevalpower : ∀ t : O, IsUnit t →
      (fun u v w => (Tensor.power P j u v w).eval t) ∈
        LocalTensor.orbit (Tensor.power T j) := by
    intro t ht
    rw [polynomial_power_eval]
    exact power_mem_restrictionOrbit (heval t ht) j
  have hdegreepower : ∀ u v w, (Tensor.power P j u v w).degree <
      Fintype.card (Fin (K * j + 1)) := by
    intro u v w
    simp only [Fintype.card_fin]
    exact lt_of_le_of_lt (polynomial_power_degree P K j hdegree u v w)
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (K * j)))
  have h := polynomial_coeff_mem_restrictionOrbit (Tensor.power T j) (Tensor.power P j)
    nodes hinj hnonzero hevalpower hdegreepower 0
  have hD : (fun u v w => (P u v w).coeff 0) = D := by
    funext u v w
    exact hconstant u v w
  rw [polynomial_power_constant, hD] at h
  exact h

end Interpolation

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Separation

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Tensor.Base -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# Concrete finite tensors and mutual restriction

Representatives use natural-number dimensions, so the quotient is a small type.
The relation is witnessed by the three actual local coefficient matrices. In
particular, no rank or restriction oracle occurs in this definition.
-/

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper

namespace CoefficientTensor

variable {X Y Z U V W X' Y' Z' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- `Restricts A B` means that the source `A` restricts to the target `B`. -/
def Restricts (A : Tensor O X Y Z) (B : Tensor O U V W) : Prop :=
  ∃ (a : U → X → O) (b : V → Y → O) (c : W → Z → O),
    B = Tensor.restrict a b c A

theorem Restricts.refl (A : Tensor O X Y Z) : Restricts A A := by
  classical
  exact ⟨_, _, _, (Tensor.restrict_identity A).symm⟩

theorem Restricts.trans [Fintype U] [Fintype V] [Fintype W]
    {A : Tensor O X Y Z} {B : Tensor O U V W} {C : Tensor O X' Y' Z'}
    (hAB : Restricts A B) (hBC : Restricts B C) : Restricts A C := by
  rcases hAB with ⟨a, b, c, rfl⟩
  rcases hBC with ⟨d, e, f, rfl⟩
  exact ⟨Tensor.composeRestrictionMatrix d a, Tensor.composeRestrictionMatrix e b,
    Tensor.composeRestrictionMatrix f c, Tensor.restrict_restrict a b c d e f A⟩

theorem Restricts.pullback (A : Tensor O X Y Z)
    (f : U → X) (g : V → Y) (h : W → Z) :
    Restricts A (Tensor.pullback f g h A) := by
  classical
  exact ⟨_, _, _, Tensor.pullback_eq_restrict f g h A⟩

theorem Restricts.rankAtMost {A : Tensor O X Y Z} {B : Tensor O U V W}
    {r : ℕ} (hAB : Restricts A B) (hA : Tensor.RankAtMost A r) :
    Tensor.RankAtMost B r := by
  rcases hAB with ⟨a, b, c, rfl⟩
  exact hA.restrict a b c

end CoefficientTensor

/-- A finite coefficient tensor with an explicit dimension on every leg. -/
structure TensorRep where
  xDim : ℕ
  yDim : ℕ
  zDim : ℕ
  coeff : Tensor O (Fin xDim) (Fin yDim) (Fin zDim)

namespace TensorRep

/-- Encode arbitrary finite coordinates by their canonical finite enumeration. -/
noncomputable def ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor O X Y Z) : TensorRep where
  xDim := Fintype.card X
  yDim := Fintype.card Y
  zDim := Fintype.card Z
  coeff := Tensor.pullback (Fintype.equivFin X).symm
    (Fintype.equivFin Y).symm (Fintype.equivFin Z).symm T

def Restricts (A B : TensorRep) : Prop := CoefficientTensor.Restricts A.coeff B.coeff

theorem Restricts.refl (A : TensorRep) : Restricts A A :=
  CoefficientTensor.Restricts.refl A.coeff

theorem Restricts.trans {A B C : TensorRep}
    (hAB : Restricts A B) (hBC : Restricts B C) : Restricts A C :=
  CoefficientTensor.Restricts.trans hAB hBC

theorem restricts_ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor O X Y Z) :
    CoefficientTensor.Restricts T (ofTensor T).coeff :=
  CoefficientTensor.Restricts.pullback T _ _ _

theorem ofTensor_restricts {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor O X Y Z) :
    CoefficientTensor.Restricts (ofTensor T).coeff T := by
  have h := CoefficientTensor.Restricts.pullback (ofTensor T).coeff
    (Fintype.equivFin X) (Fintype.equivFin Y) (Fintype.equivFin Z)
  have heq : Tensor.pullback (Fintype.equivFin X) (Fintype.equivFin Y)
      (Fintype.equivFin Z) (ofTensor T).coeff = T := by
    funext x y z
    simp only [ofTensor, Tensor.pullback, Equiv.symm_apply_apply]
  rcases h with ⟨a, b, c, hc⟩
  exact ⟨a, b, c, heq.symm.trans hc⟩

theorem Restricts.ofTensor {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor O X Y Z} {U' : Tensor O U V W}
    (h : CoefficientTensor.Restricts T U') : Restricts (ofTensor T) (ofTensor U') :=
  (ofTensor_restricts T).trans (h.trans (restricts_ofTensor U'))

/-- Mutual actual restriction, allowing unused or zero coordinates. -/
def Equivalent (A B : TensorRep) : Prop := Restricts A B ∧ Restricts B A

instance mutualRestriction : Setoid TensorRep where
  r := Equivalent
  iseqv := ⟨fun A => ⟨.refl A, .refl A⟩,
    fun h => ⟨h.2, h.1⟩,
    fun hAB hBC => ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩⟩

theorem equivalent_ofTensor_coeff (A : TensorRep) : Equivalent (ofTensor A.coeff) A :=
  ⟨ofTensor_restricts A.coeff, restricts_ofTensor A.coeff⟩

end TensorRep

/-- The actual finite-tensor restriction quotient of the paper. -/
def TensorClass := Quotient TensorRep.mutualRestriction

namespace TensorClass

def ofRep (A : TensorRep) : TensorClass := Quotient.mk _ A

noncomputable def ofTensor {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor O X Y Z) : TensorClass := ofRep (TensorRep.ofTensor T)

theorem ofRep_eq {A B : TensorRep} (h : TensorRep.Equivalent A B) :
    ofRep A = ofRep B := Quotient.sound h

theorem ofTensor_coeff (A : TensorRep) : ofTensor A.coeff = ofRep A :=
  ofRep_eq (TensorRep.equivalent_ofTensor_coeff A)

theorem ofTensor_eq {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor O X Y Z} {S : Tensor O U V W}
    (hTS : CoefficientTensor.Restricts T S)
    (hST : CoefficientTensor.Restricts S T) : ofTensor T = ofTensor S :=
  ofRep_eq ⟨TensorRep.Restricts.ofTensor hTS, TensorRep.Restricts.ofTensor hST⟩

theorem ofTensor_pullback_equiv {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor O X Y Z) (f : U ≃ X) (g : V ≃ Y) (h : W ≃ Z) :
    ofTensor (Tensor.pullback f g h T) = ofTensor T := by
  apply ofTensor_eq
  · have h' := CoefficientTensor.Restricts.pullback (Tensor.pullback f g h T)
      f.symm g.symm h.symm
    have heq : Tensor.pullback f.symm g.symm h.symm (Tensor.pullback f g h T) = T := by
      funext x y z
      simp only [Tensor.pullback, Equiv.apply_symm_apply]
    rw [heq] at h'
    exact h'
  · exact CoefficientTensor.Restricts.pullback T f g h

instance : LE TensorClass where
  le A B := Quotient.liftOn₂ A B (fun a b => TensorRep.Restricts b a) (by
    intro A B A' B' hA hB
    apply propext
    exact ⟨fun h => hB.2.trans (h.trans hA.1),
      fun h => hB.1.trans (h.trans hA.2)⟩)

instance : PartialOrder TensorClass where
  le := (· ≤ ·)
  le_refl := by
    intro A
    induction A using Quotient.inductionOn with | h a =>
      exact TensorRep.Restricts.refl a
  le_trans := by
    intro A B C
    induction A using Quotient.inductionOn with | h A =>
      induction B using Quotient.inductionOn with | h B =>
        induction C using Quotient.inductionOn with | h C =>
          exact fun hAB hBC => TensorRep.Restricts.trans hBC hAB
  le_antisymm := by
    intro A B
    induction A using Quotient.inductionOn with | h A =>
      induction B using Quotient.inductionOn with | h B =>
        exact fun hAB hBA => Quotient.sound ⟨hBA, hAB⟩

theorem ofTensor_le {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor O X Y Z} {S : Tensor O U V W}
    (h : CoefficientTensor.Restricts T S) : ofTensor S ≤ ofTensor T :=
  TensorRep.Restricts.ofTensor h

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Tensor.Blocks -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# Heterogeneous direct sums and restrictions

The two summands retain separate coordinates on every leg. Cross coefficients
are zero, and block diagonal local matrices give actual restriction witnesses.
-/

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.CoefficientTensor

section Algebra

variable {K X Y Z U V W X' Y' Z' U' V' W' : Type*} [CommSemiring K]

/-- Direct sum of tensors whose three coordinate spaces may all differ. -/
def blockSum (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor K (X ⊕ U) (Y ⊕ V) (Z ⊕ W)
  | .inl x, .inl y, .inl z => T x y z
  | .inr u, .inr v, .inr w => S u v w
  | _, _, _ => 0

/-- Block diagonal local coefficient matrix, with no cross-summand maps. -/
def blockMatrix (A : X' → X → K) (D : U' → U → K) :
    (X' ⊕ U') → (X ⊕ U) → K
  | .inl x', .inl x => A x' x
  | .inr u', .inr u => D u' u
  | _, _ => 0

@[simp] theorem blockSum_inl (T : Tensor K X Y Z) (S : Tensor K U V W)
    (x : X) (y : Y) (z : Z) :
    blockSum T S (.inl x) (.inl y) (.inl z) = T x y z := rfl

@[simp] theorem blockSum_inr (T : Tensor K X Y Z) (S : Tensor K U V W)
    (u : U) (v : V) (w : W) :
    blockSum T S (.inr u) (.inr v) (.inr w) = S u v w := rfl

/-- Independent restrictions on the two summands combine into one restriction
on their full direct sum, including every vanishing cross coefficient. -/
theorem restrict_blockSum
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (D : U' → U → K) (E : V' → V → K) (F : W' → W → K)
    (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor.restrict (blockMatrix A D) (blockMatrix B E) (blockMatrix C F)
      (blockSum T S) = blockSum (Tensor.restrict A B C T) (Tensor.restrict D E F S) := by
  funext x y z
  rcases x with x | u <;> rcases y with y | v <;> rcases z with z | w <;>
    simp [Tensor.restrict, blockSum, blockMatrix, Fintype.sum_sum_type]

/-- Relabel the coordinates of each summand independently. -/
theorem pullback_blockSum (T : Tensor K X Y Z) (S : Tensor K U V W)
    (a : X' → X) (b : Y' → Y) (c : Z' → Z)
    (d : U' → U) (e : V' → V) (f : W' → W) :
    Tensor.pullback (Sum.map a d) (Sum.map b e) (Sum.map c f) (blockSum T S) =
      blockSum (Tensor.pullback a b c T) (Tensor.pullback d e f S) := by
  funext x y z
  rcases x with x | u <;> rcases y with y | v <;> rcases z with z | w <;> rfl

end Algebra

section Restriction

variable {X Y Z U V W X' Y' Z' U' V' W' : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]
variable [Fintype U] [Fintype V] [Fintype W]

/-- Restriction is compatible with heterogeneous tensor direct sums. -/
theorem Restricts.blockSum
    {T : Tensor O X Y Z} {T' : Tensor O X' Y' Z'}
    {S : Tensor O U V W} {S' : Tensor O U' V' W'}
    (hT : Restricts T T') (hS : Restricts S S') :
    Restricts (blockSum T S) (blockSum T' S') := by
  rcases hT with ⟨A, B, C, rfl⟩
  rcases hS with ⟨D, E, F, rfl⟩
  exact ⟨blockMatrix A D, blockMatrix B E, blockMatrix C F,
    (restrict_blockSum A B C D E F T S).symm⟩

/-- Restriction is compatible with tensor products through the actual products
of the three local coefficient matrices. -/
theorem Restricts.product
    {T : Tensor O X Y Z} {T' : Tensor O X' Y' Z'}
    {S : Tensor O U V W} {S' : Tensor O U' V' W'}
    (hT : Restricts T T') (hS : Restricts S S') :
    Restricts (Tensor.product T S) (Tensor.product T' S') := by
  rcases hT with ⟨A, B, C, rfl⟩
  rcases hS with ⟨D, E, F, rfl⟩
  exact ⟨fun x u => A x.1 u.1 * D x.2 u.2,
    fun y v => B y.1 v.1 * E y.2 v.2,
    fun z w => C z.1 w.1 * F z.2 w.2,
    (Tensor.restrict_product A B C D E F T S).symm⟩

end Restriction

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.CoefficientTensor

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Tensor.Rank -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# Actual finite tensor rank

The natural tensor is the diagonal coefficient tensor. Its local restrictions
are exactly the tensors admitting the corresponding number of rank-one terms.
Every finite coefficient tensor has such a decomposition, obtained by expanding
its individual coefficients. Exact rank is therefore a genuine minimum.
-/

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper
namespace CoefficientTensor

/-- The diagonal tensor with `n` independent scalar products. -/
def natTensor (n : ℕ) : Tensor O (Fin n) (Fin n) (Fin n) :=
  fun x y z => if x = y ∧ x = z then 1 else 0

theorem restrict_natTensor {X Y Z : Type*} (n : ℕ)
    (a : X → Fin n → O) (b : Y → Fin n → O) (c : Z → Fin n → O) :
    Tensor.restrict a b c (natTensor n) =
      fun x y z => ∑ i, a x i * b y i * c z i := by
  classical
  funext x y z
  simp [Tensor.restrict, natTensor, mul_ite, ite_and]

theorem rankAtMost_natTensor (n : ℕ) : Tensor.RankAtMost (natTensor n) n := by
  classical
  refine ⟨fun i x => if i = x then 1 else 0,
    fun i y => if i = y then 1 else 0,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  by_cases hxy : x = y <;> by_cases hxz : x = z <;>
    simp_all [natTensor, Tensor.rankOne, mul_ite, eq_comm]

/-- This equivalence exposes all three local matrices of the restriction. -/
theorem rankAtMost_iff_natTensor_restricts {X Y Z : Type*}
    (T : Tensor O X Y Z) (n : ℕ) :
    Tensor.RankAtMost T n ↔ Restricts (natTensor n) T := by
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun x i => a i x, fun y i => b i y, fun z i => c i z, ?_⟩
    simpa only [restrict_natTensor, Tensor.rankOne] using h
  · intro h
    exact h.rankAtMost (rankAtMost_natTensor n)

/-- The diagonal tensor on a sum of dimensions separates into its two blocks
under the actual standard bijection of finite coordinate sets. -/
theorem natTensor_add_pullback (r s : ℕ) :
    Tensor.pullback (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s))
      finSumFinEquiv finSumFinEquiv (natTensor (r + s)) =
      blockSum (natTensor r) (natTensor s) := by
  funext x y z
  simp only [Tensor.pullback, natTensor, Equiv.apply_eq_iff_eq]
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [blockSum, natTensor]

theorem natTensor_add_restricts (r s : ℕ) :
    Restricts (natTensor (r + s)) (blockSum (natTensor r) (natTensor s)) := by
  have h := Restricts.pullback (natTensor (r + s))
    (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)) finSumFinEquiv finSumFinEquiv
  rwa [natTensor_add_pullback] at h

theorem rankAtMost_blockSum {X Y Z U V W : Type*}
    {T : Tensor O X Y Z} {S : Tensor O U V W} {r s : ℕ}
    (hT : Tensor.RankAtMost T r) (hS : Tensor.RankAtMost S s) :
    Tensor.RankAtMost (blockSum T S) (r + s) := by
  apply (rankAtMost_iff_natTensor_restricts (blockSum T S) (r + s)).mpr
  exact (natTensor_add_restricts r s).trans
    (((rankAtMost_iff_natTensor_restricts T r).mp hT).blockSum
      ((rankAtMost_iff_natTensor_restricts S s).mp hS))

variable {X Y Z U V W : Type*}
variable [Fintype X] [Fintype Y] [Fintype Z]

/-- Expand each actual coefficient into a separate rank-one tensor. -/
theorem rankAtMost_card (T : Tensor O X Y Z) :
    Tensor.RankAtMost T (Fintype.card (X × Y × Z)) := by
  classical
  let a : (X × Y × Z) → X → O :=
    fun p x => if p.1 = x then T p.1 p.2.1 p.2.2 else 0
  let b : (X × Y × Z) → Y → O := fun p y => if p.2.1 = y then 1 else 0
  let c : (X × Y × Z) → Z → O := fun p z => if p.2.2 = z then 1 else 0
  have h := Tensor.rankAtMost_sum_rankOne a b c
  have heq : (fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z) = T := by
    funext x y z
    simp [a, b, c, Tensor.rankOne, Fintype.sum_prod_type, mul_ite]
  rwa [heq] at h

theorem rankAtMost_finite (T : Tensor O X Y Z) :
    ∃ n : ℕ, Tensor.RankAtMost T n :=
  ⟨_, rankAtMost_card T⟩

/-- Selecting the first coordinates realizes the usual comparison of diagonal
tensors by actual local coefficient matrices. -/
theorem natTensor_restricts_of_le {r s : ℕ} (h : r ≤ s) :
    Restricts (natTensor s) (natTensor r) := by
  have hp := Restricts.pullback (natTensor s) (Fin.castLE h) (Fin.castLE h) (Fin.castLE h)
  have heq : Tensor.pullback (Fin.castLE h) (Fin.castLE h) (Fin.castLE h)
      (natTensor s) = natTensor r := by
    funext x y z
    simp [Tensor.pullback, natTensor, Fin.ext_iff]
  rwa [heq] at hp

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem rankAtMost_mono {T : Tensor O X Y Z} {r s : ℕ}
    (hT : Tensor.RankAtMost T r) (hrs : r ≤ s) : Tensor.RankAtMost T s := by
  apply (rankAtMost_iff_natTensor_restricts T s).mpr
  exact (natTensor_restricts_of_le hrs).trans
    ((rankAtMost_iff_natTensor_restricts T r).mp hT)

theorem unit_restricts_natTensor_one {T : Tensor O X Y Z} (hT : ∃ x y z, T x y z = 1) :
    Restricts T (natTensor 1) := by
  classical
  obtain ⟨x, y, z, hxyz⟩ := hT
  refine ⟨fun _ i => if i = x then 1 else 0,
    fun _ j => if j = y then 1 else 0,
    fun _ k => if k = z then 1 else 0, ?_⟩
  funext i j k
  have hij : i = j := Subsingleton.elim _ _
  have hik : i = k := Subsingleton.elim _ _
  subst j
  subst k
  simp [Tensor.restrict, natTensor, ite_mul, mul_ite, hxyz]

/-- The least size of an actual rank-one decomposition. -/
noncomputable def rank (T : Tensor O X Y Z) : ℕ := by
  classical
  exact Nat.find (rankAtMost_finite T)

theorem rank_spec (T : Tensor O X Y Z) : Tensor.RankAtMost T (rank T) := by
  classical
  exact Nat.find_spec (rankAtMost_finite T)

theorem rank_le_iff (T : Tensor O X Y Z) (n : ℕ) :
    rank T ≤ n ↔ Tensor.RankAtMost T n := by
  classical
  constructor
  · exact rankAtMost_mono (rank_spec T)
  · exact Nat.find_min' (rankAtMost_finite T)

theorem rank_mono [Fintype U] [Fintype V] [Fintype W]
    {T : Tensor O X Y Z} {S : Tensor O U V W} (h : Restricts T S) :
    rank S ≤ rank T :=
  (rank_le_iff S _).mpr (h.rankAtMost (rank_spec T))

theorem rank_product_le [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor O X Y Z) (S : Tensor O U V W) :
    rank (Tensor.product T S) ≤ rank T * rank S :=
  (rank_le_iff _ _).mpr ((rank_spec T).product (rank_spec S))

theorem rank_blockSum_le [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor O X Y Z) (S : Tensor O U V W) :
    rank (blockSum T S) ≤ rank T + rank S :=
  (rank_le_iff _ _).mpr (rankAtMost_blockSum (rank_spec T) (rank_spec S))

theorem rank_eq_zero_iff (T : Tensor O X Y Z) : rank T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have hr := rank_spec T
    rw [h] at hr
    rcases hr with ⟨a, b, c, heq⟩
    funext x y z
    simpa using congrFun (congrFun (congrFun heq x) y) z
  · rintro rfl
    exact Nat.eq_zero_of_le_zero
      ((rank_le_iff (0 : Tensor O X Y Z) 0).mpr Tensor.rankAtMost_zero)

end CoefficientTensor

namespace TensorRep

noncomputable def rank (T : TensorRep) : ℕ := CoefficientTensor.rank T.coeff

theorem Restricts.rank_le {A B : TensorRep} (h : Restricts A B) : rank B ≤ rank A :=
  CoefficientTensor.rank_mono h

theorem Equivalent.rank_eq {A B : TensorRep} (h : Equivalent A B) : rank A = rank B :=
  Nat.le_antisymm h.2.rank_le h.1.rank_le

end TensorRep

namespace TensorClass

theorem ofTensor_natTensor_add (r s : ℕ) :
    ofTensor (CoefficientTensor.natTensor (r + s)) =
      ofTensor (CoefficientTensor.blockSum
        (CoefficientTensor.natTensor r) (CoefficientTensor.natTensor s)) := by
  have h := ofTensor_pullback_equiv (CoefficientTensor.natTensor (r + s))
    (finSumFinEquiv : Fin r ⊕ Fin s ≃ Fin (r + s)) finSumFinEquiv finSumFinEquiv
  rw [CoefficientTensor.natTensor_add_pullback] at h
  exact h.symm

theorem ofTensor_natTensor_one :
    ofTensor (CoefficientTensor.natTensor 1) =
      ofTensor (fun (_ _ _ : PUnit) => (1 : O)) := by
  let e : PUnit ≃ Fin 1 := Equiv.ofUnique _ _
  have h := ofTensor_pullback_equiv (CoefficientTensor.natTensor 1) e e e
  have heq : Tensor.pullback e e e (CoefficientTensor.natTensor 1) =
      fun (_ _ _ : PUnit) => (1 : O) := by
    funext x y z
    have hxy : x = y := Subsingleton.elim _ _
    have hxz : x = z := Subsingleton.elim _ _
    subst y
    subst z
    simp [Tensor.pullback, CoefficientTensor.natTensor]
  rw [heq] at h
  exact h.symm

theorem ofTensor_natTensor_zero :
    ofTensor (CoefficientTensor.natTensor 0) =
      ofTensor (0 : Tensor O Empty Empty Empty) := by
  apply ofTensor_eq
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x
    exact Empty.elim x
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x
    exact Fin.elim0 x

/-- Exact rank is invariant under mutual local restriction. -/
noncomputable def rank : TensorClass → ℕ :=
  Quotient.lift TensorRep.rank (fun _ _ h => h.rank_eq)

@[simp] theorem rank_ofRep (T : TensorRep) : rank (ofRep T) = T.rank := rfl

theorem rank_mono {A B : TensorClass} (h : A ≤ B) : rank A ≤ rank B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.rank_le h

theorem rank_ofTensor {X Y Z : Type*} (T : Tensor O X Y Z) [Fintype X] [Fintype Y] [Fintype Z] :
    rank (ofTensor T) = CoefficientTensor.rank T := by
  apply Nat.le_antisymm
  · exact CoefficientTensor.rank_mono (TensorRep.restricts_ofTensor T)
  · exact CoefficientTensor.rank_mono (TensorRep.ofTensor_restricts T)

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Integral.Upper


