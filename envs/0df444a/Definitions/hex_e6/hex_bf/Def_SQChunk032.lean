-- Prove2me | Definitions.hex_e6.hex_bf.Def_SQChunk032
-- name    : SQChunk032
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:11:51.82051+00:00
-- url     : https://prove2.me/theorems/e6bfddf0-00ae-5d00-8ffc-e3a1586435e1
-- title:
--   SquareExp chunk 32
-- statement:
--   Chunk 32 of squareexp definition chain after SQChunk031. Predecessor SQChunk031 job 03eb00b6 PUBLISHED theorem 148f83d0-d04c-5b45-bd98-3fc3b47345cb this run (harvest-run107-job-03eb00b6.json asserted; COMPILING run106); chunk_32.metadata STAGED-READY sandbox lake build OK sha==gate FULL64; L1 import Definitions.Def_SQChunk029, L3 ..031; 0 bans incl comments; stripped name SQChunk032.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_32.lean (gate run107).

import Definitions.hex_41.hex_12.Def_SQChunk029
import Definitions.hex_4d.hex_e1.Def_SQChunk030
import Definitions.hex_14.hex_8f.Def_SQChunk031
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Character.Degeneration -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# Characters and polynomial degenerations

Restriction monotonicity suffices for a polynomial degeneration.  For each
fixed family, interpolation of its tensor powers costs only linearly many
copies.  The elementary estimate below removes that overhead without any
assumed continuity of the character.
-/

noncomputable section

open scoped NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-- A fixed linear overhead cannot mask a strictly larger exponential rate.
The proof uses Bernoulli's inequality twice, rather than a limit theorem. -/
theorem le_of_pow_le_linear_mul_pow (a b K : ℝ)
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (_hK : 0 ≤ K)
    (h : ∀ n : ℕ, b ^ n ≤ (K * (n : ℝ) + 1) * a ^ n) : b ≤ a := by
  by_contra hba
  have hab : a < b := lt_of_not_ge hba
  have ha' : 0 < a := by
    by_contra hapos
    have haz : a = 0 := le_antisymm (le_of_not_gt hapos) ha
    have hh := h 1
    simp only [pow_one, Nat.cast_one, mul_one, haz, mul_zero] at hh
    linarith
  let r := b / a
  have hr : 1 < r := (lt_div_iff₀ ha').mpr (by simpa using hab)
  have hrpow : ∀ n : ℕ, r ^ n ≤ K * (n : ℝ) + 1 := by
    intro n
    dsimp [r]
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos ha' n)).mpr (h n)
  have hdelta : 0 < (r - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((2 * K + 1) / (r - 1) ^ 2))
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hngap : 2 * K + 1 < (n : ℝ) * (r - 1) ^ 2 :=
    (div_lt_iff₀ hdelta).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ r) n
  have hsmall : 0 ≤ (n : ℝ) * (r - 1) := mul_nonneg hn0.le (sub_pos.mpr hr).le
  have hsq : ((n : ℝ) * (r - 1)) ^ 2 ≤ (r ^ n) ^ 2 := by
    have hrn : 0 ≤ r ^ n := pow_nonneg (by linarith) n
    nlinarith
  have hupper := hrpow (n * 2)
  rw [pow_mul] at hupper
  push_cast at hupper
  have hstrict := mul_lt_mul_of_pos_left hngap hn0
  nlinarith

namespace TensorClass

/-- Every normalized restriction-monotone character is monotone on the
constant coefficient of an actual bounded polynomial restriction family.
The degree is fixed before the tensor-power argument is applied. -/
theorem Character.polynomial_constant_le (f : Character)
    {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor O X Y Z) (D : Tensor O U V W)
    (P : Tensor (Polynomial O) U V W) (K : ℕ)
    (hconstant : ∀ u v w, (P u v w).coeff 0 = D u v w)
    (hdegree : ∀ u v w, (P u v w).degree ≤ K)
    (heval : ∀ t : O, IsUnit t →
      (fun u v w => (P u v w).eval t) ∈ LocalTensor.orbit T) :
    f (ofTensor D) ≤ f (ofTensor T) := by
  have hpower : ∀ j : ℕ,
      (f (ofTensor D)) ^ j ≤ (K * j + 1 : ℝ≥0) * (f (ofTensor T)) ^ j := by
    intro j
    have hr := Separation.polynomial_power_mem_restrictionOrbit
      T D P K hconstant hdegree heval j
    have hmono := f.monotone' (ofTensor_le hr)
    simpa only [Character.map_directSum_const, Character.map_power_tensor,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one] using hmono
  have hreal := le_of_pow_le_linear_mul_pow
    (f (ofTensor T) : ℝ) (f (ofTensor D) : ℝ) (K : ℝ)
    (f (ofTensor T)).coe_nonneg (f (ofTensor D)).coe_nonneg (Nat.cast_nonneg K)
    (fun j => by exact_mod_cast hpower j)
  exact_mod_cast hreal

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Character.DirectSum -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# Character values of full direct sums

Every summand has independent coordinates on all three legs.  This file does
not apply additivity to a tensor whose first leg is shared.
-/

noncomputable section

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

private def headTailProduct (n : ℕ) (X : Type*) :
    (Fin (n + 1) × X) ≃ X ⊕ (Fin n × X) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  invFun
    | .inl x => (0, x)
    | .inr p => (p.1.succ, p.2)
  left_inv p := by
    rcases p with ⟨i, x⟩
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with x | ⟨i, x⟩ <;> rfl

theorem ofTensor_directSum_fin {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ)
    (A : Fin n → Tensor O X Y Z) :
    ofTensor (Tensor.directSum A) = ∑ i, ofTensor (A i) := by
  classical
  induction n with
  | zero =>
    have hzero : Tensor.directSum A = 0 := by
      funext x
      exact Fin.elim0 x.1
    rw [hzero, ofTensor_zero]
    simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => A i.succ), ofTensor_add]
    have heq : Tensor.pullback (headTailProduct n X) (headTailProduct n Y)
        (headTailProduct n Z)
        (CoefficientTensor.blockSum (A 0) (Tensor.directSum (fun i => A i.succ))) =
        Tensor.directSum A := by
      funext x y z
      rcases x with ⟨i, x⟩
      rcases y with ⟨j, y⟩
      rcases z with ⟨k, z⟩
      refine Fin.cases ?_ (fun i => ?_) i <;>
        refine Fin.cases ?_ (fun j => ?_) j <;>
        refine Fin.cases ?_ (fun k => ?_) k <;>
        simp [Tensor.pullback, headTailProduct, CoefficientTensor.blockSum,
          Tensor.directSum, eq_comm]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

theorem Character.map_directSum_fin (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ)
    (A : Fin n → Tensor O X Y Z) :
    f (ofTensor (Tensor.directSum A)) = ∑ i, f (ofTensor (A i)) := by
  rw [ofTensor_directSum_fin]
  exact map_sum f.toHom _ _

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

/-! unit 2: OAI.LinearAlgebra.TensorSpectrum.Additive.States -/
/-!
# The compact additive-state space in Appendix A.1

This file proves the topological reduction to a finite inconsistent system. It
does not assert that this system has a solution: ruling out a finite obstruction
also requires the integer cone certificate and the tensor rank-growth argument.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- Normalized additive monotone states with the additional detection inequality.
Multiplicativity is deliberately not included. -/
def stateSet (T : S) (k : ℕ) : Set (S → ℝ) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    Monotone f ∧ ∀ s, (k : ℝ) * f s ≤ f (T * s)}

/-- Individual conditions, each of which uses only finitely many coordinates. -/
inductive StateConstraint (S : Type*) [CommSemiring S] [PartialOrder S] where
  | zero
  | one
  | add (x y : S)
  | order (x y : S) (h : x ≤ y)
  | detect (s : S)

def StateConstraint.Holds (T : S) (k : ℕ) (f : S → ℝ) :
    StateConstraint S → Prop
  | .zero => f 0 = 0
  | .one => f 1 = 1
  | .add x y => f (x + y) = f x + f y
  | .order x y _ => f x ≤ f y
  | .detect s => (k : ℝ) * f s ≤ f (T * s)

theorem mem_stateSet_iff (T : S) (k : ℕ) (f : S → ℝ) :
    f ∈ stateSet T k ↔ ∀ c : StateConstraint S, c.Holds T k f := by
  constructor
  · rintro ⟨hzero, hone, hadd, hmono, hdetect⟩ c
    cases c with
    | zero => exact hzero
    | one => exact hone
    | add x y => exact hadd x y
    | order x y h => exact hmono h
    | detect s => exact hdetect s
  · intro h
    exact ⟨h .zero, h .one, fun x y => h (.add x y),
      fun _ _ hxy => h (.order _ _ hxy), fun s => h (.detect s)⟩

theorem StateConstraint.isClosed (T : S) (k : ℕ) (c : StateConstraint S) :
    IsClosed {f : S → ℝ | c.Holds T k f} := by
  cases c with
  | zero => exact isClosed_eq (continuous_apply 0) continuous_const
  | one => exact isClosed_eq (continuous_apply 1) continuous_const
  | add x y =>
    exact isClosed_eq (continuous_apply (x + y))
      ((continuous_apply x).add (continuous_apply y))
  | order x y _ => exact isClosed_le (continuous_apply x) (continuous_apply y)
  | detect s =>
    exact isClosed_le (continuous_const.mul (continuous_apply s))
      (continuous_apply (T * s))

theorem stateSet_isClosed (T : S) (k : ℕ) : IsClosed (stateSet T k) := by
  have heq : stateSet T k = ⋂ c : StateConstraint S, {f | c.Holds T k f} := by
    ext f
    simp only [mem_iInter, mem_ofPred_eq, mem_stateSet_iff]
  rw [heq]
  exact isClosed_iInter fun c => c.isClosed T k

theorem state_natCast {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (n : ℕ) : f (n : S) = (n : ℝ) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using hf.1
  | succ n ih =>
    rw [Nat.cast_succ, hf.2.2.1, ih, hf.2.1, Nat.cast_succ]

/-- The coordinate box uses ordinary rank only as a finite upper bound. -/
def coordinateBox (R : S → ℕ) : Set (S → ℝ) :=
  {f | ∀ s, f s ∈ Icc 0 (R s : ℝ)}

omit [CommSemiring S] [PartialOrder S] in
theorem coordinateBox_isCompact (R : S → ℕ) : IsCompact (coordinateBox R) :=
  isCompact_pi_infinite fun _ => isCompact_Icc

theorem stateSet_subset_coordinateBox (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    stateSet T k ⊆ coordinateBox R := by
  intro f hf s
  constructor
  · simpa only [hf.1] using hf.2.2.2.1 (hzero s)
  · simpa only [state_natCast hf] using hf.2.2.2.1 (hR s)

theorem stateSet_isCompact (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    IsCompact (stateSet T k) :=
  (coordinateBox_isCompact R).of_isClosed_subset (stateSet_isClosed T k)
    (stateSet_subset_coordinateBox T k R hzero hR)

theorem stateSet_convex (T : S) (k : ℕ) : Convex ℝ (stateSet T k) := by
  intro f hf g hg a b ha hb hab
  change a * f 0 + b * g 0 = 0 ∧ a * f 1 + b * g 1 = 1 ∧
    (∀ x y, a * f (x + y) + b * g (x + y) =
      (a * f x + b * g x) + (a * f y + b * g y)) ∧
    Monotone (fun x => a * f x + b * g x) ∧
    ∀ s, (k : ℝ) * (a * f s + b * g s) ≤
      a * f (T * s) + b * g (T * s)
  refine ⟨by rw [hf.1, hg.1]; ring, by simpa [hf.2.1, hg.2.1] using hab, ?_, ?_, ?_⟩
  · intro x y
    rw [hf.2.2.1, hg.2.2.1]
    ring
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.1 hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.1 hxy) hb)
  · intro s
    have h := add_le_add (mul_le_mul_of_nonneg_left (hf.2.2.2.2 s) ha)
      (mul_le_mul_of_nonneg_left (hg.2.2.2.2 s) hb)
    nlinarith

/-- Compactness gives an actual finite subsystem when no state exists. -/
theorem finite_inconsistent_subsystem (T : S) (k : ℕ) (R : S → ℕ)
    (hnone : stateSet T k = ∅) :
    ∃ F : Finset (StateConstraint S),
      ¬ ∃ f ∈ coordinateBox R, ∀ c ∈ F, c.Holds T k f := by
  have hempty : (coordinateBox R ∩
      ⋂ c : StateConstraint S, {f | c.Holds T k f}) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro f ⟨_, hf⟩
    have hstate : f ∈ stateSet T k := (mem_stateSet_iff T k f).mpr
      (by simpa only [mem_iInter, mem_ofPred_eq] using hf)
    rw [hnone] at hstate
    exact hstate
  obtain ⟨F, hF⟩ := (coordinateBox_isCompact R).elim_finite_subfamily_closed
    (fun c : StateConstraint S => {f | c.Holds T k f})
    (fun c => c.isClosed T k) hempty
  refine ⟨F, ?_⟩
  rintro ⟨f, hf, hconstraints⟩
  have hmem : f ∈ coordinateBox R ∩
      ⋂ c ∈ F, {f | c.Holds T k f} :=
    ⟨hf, by simpa only [mem_iInter, mem_ofPred_eq] using hconstraints⟩
  rw [hF] at hmem
  exact hmem

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 3: OAI.LinearAlgebra.TensorSpectrum.Additive.Finite -/
/-! The compactness obstruction can be restricted to finitely many coordinates,
including the unit. Outside those coordinates, zero is a valid box coordinate.
This is the concrete finite-dimensional input to rational linear elimination. -/

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

noncomputable def StateConstraint.coordinates (T : S) : StateConstraint S → Finset S := by
  classical
  exact fun c => match c with
    | .zero => {0}
    | .one => {1}
    | .add x y => {x + y, x, y}
    | .order x y _ => {x, y}
    | .detect s => {T * s, s}

theorem StateConstraint.holds_congr (T : S) (k : ℕ) (c : StateConstraint S)
    {f g : S → ℝ} (h : ∀ x ∈ c.coordinates T, f x = g x) :
    c.Holds T k f ↔ c.Holds T k g := by
  classical
  cases c with
  | zero => simp only [StateConstraint.Holds, h 0 (by simp [StateConstraint.coordinates])]
  | one => simp only [StateConstraint.Holds, h 1 (by simp [StateConstraint.coordinates])]
  | add x y =>
    simp only [StateConstraint.Holds, h (x + y) (by simp [StateConstraint.coordinates]),
      h x (by simp [StateConstraint.coordinates]), h y (by simp [StateConstraint.coordinates])]
  | order x y hxy =>
    simp only [StateConstraint.Holds, h x (by simp [StateConstraint.coordinates]),
      h y (by simp [StateConstraint.coordinates])]
  | detect s =>
    simp only [StateConstraint.Holds, h (T * s) (by simp [StateConstraint.coordinates]),
      h s (by simp [StateConstraint.coordinates])]

/-- A finite obstruction includes only these coordinate bounds; no infinite
system is passed silently to the finite rational cone theorem. -/
theorem finite_coordinate_obstruction (T : S) (k : ℕ) (R : S → ℕ)
    (hnone : stateSet T k = ∅) :
    ∃ (F : Finset (StateConstraint S)) (U : Finset S),
      0 ∈ U ∧ 1 ∈ U ∧
      (∀ c ∈ F, c.coordinates T ⊆ U) ∧
      ¬ ∃ f : S → ℝ, (∀ s ∈ U, f s ∈ Icc 0 (R s : ℝ)) ∧
        ∀ c ∈ F, c.Holds T k f := by
  classical
  obtain ⟨F, hF⟩ := finite_inconsistent_subsystem T k R hnone
  let U : Finset S := {0, 1} ∪ F.biUnion (fun c => c.coordinates T)
  have hsub : ∀ c ∈ F, c.coordinates T ⊆ U := by
    intro c hc x hx
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩))
  refine ⟨F, U, by simp [U], by simp [U], hsub, ?_⟩
  rintro ⟨f, hbox, hconstraints⟩
  let g : S → ℝ := fun s => if s ∈ U then f s else 0
  apply hF
  refine ⟨g, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ U
    · simpa only [g, if_pos hs] using hbox s hs
    · simp only [g, if_neg hs, mem_Icc, le_refl, true_and]
      positivity
  · intro c hc
    apply (c.holds_congr T k (f := f) (g := g) ?_).mp (hconstraints c hc)
    intro x hx
    simp only [g, if_pos (hsub c hc hx)]

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 4: OAI.LinearAlgebra.TensorSpectrum.AdditiveCone.Denominators -/
/-!
# Clearing denominators in finite rational cones

A single positive natural number clears every denominator of a finite rational
coefficient vector. The resulting integer vector preserves nonnegativity. The
last two lemmas transport finite linear identities through this construction.
-/

namespace OAI.LinearAlgebra.TensorSpectrum.AdditiveCone

open scoped BigOperators

/-- A common positive denominator for a finite rational vector, with signs
preserved coordinatewise. The product construction includes the empty type. -/
theorem exists_pos_nat_mul_eq_int {ι : Type*} [Fintype ι] (c : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ,
      (∀ i, (z i : ℚ) = (m : ℚ) * c i) ∧
      (∀ i, 0 ≤ c i → 0 ≤ z i) := by
  classical
  let m : ℕ := ∏ i, (c i).den
  let z : ι → ℤ := fun i =>
    (∏ j ∈ Finset.univ.erase i, (c j).den : ℕ) * (c i).num
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (c i).den_pos.ne')
  refine ⟨m, hm, z, ?_, ?_⟩
  · intro i
    have hprod : m = (∏ j ∈ Finset.univ.erase i, (c j).den) * (c i).den :=
      (Finset.prod_erase_mul Finset.univ (fun j => (c j).den)
        (Finset.mem_univ i)).symm
    dsimp only [z]
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hprod, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
  · intro i hi
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Rat.num_nonneg.mpr hi)

/-- A nonnegative rational coefficient vector has a positive integral scaling
which is a nonnegative integer coefficient vector. -/
theorem exists_nonneg_int_scaling {ι : Type*} [Fintype ι]
    (c : ι → ℚ) (hc : ∀ i, 0 ≤ c i) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ,
      (∀ i, 0 ≤ z i) ∧ (∀ i, (z i : ℚ) = (m : ℚ) * c i) := by
  obtain ⟨m, hm, z, hz, hnonneg⟩ := exists_pos_nat_mul_eq_int c
  exact ⟨m, hm, z, fun i => hnonneg i (hc i), hz⟩

/-- Scaling rational coefficients scales each finite integer linear form. -/
theorem cast_sum_mul_of_cleared {ι : Type*} [Fintype ι]
    {c : ι → ℚ} {z : ι → ℤ} {m : ℕ}
    (hz : ∀ i, (z i : ℚ) = (m : ℚ) * c i) (v : ι → ℤ) :
    ((∑ i, z i * v i : ℤ) : ℚ) = (m : ℚ) * ∑ i, c i * (v i : ℚ) := by
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul, hz i, mul_assoc]

/-- A rational linear identity becomes an integer linear identity once its
coefficients have been cleared. -/
theorem sum_mul_eq_nat_mul_of_cleared {ι : Type*} [Fintype ι]
    {c : ι → ℚ} {z : ι → ℤ} {m : ℕ}
    (hz : ∀ i, (z i : ℚ) = (m : ℚ) * c i) (v : ι → ℤ) (b : ℤ)
    (h : ∑ i, c i * (v i : ℚ) = (b : ℚ)) :
    ∑ i, z i * v i = (m : ℤ) * b := by
  apply Rat.intCast_injective
  rw [cast_sum_mul_of_cleared hz v, h, Int.cast_mul, Int.cast_natCast]

end OAI.LinearAlgebra.TensorSpectrum.AdditiveCone

/-! unit 5: OAI.LinearAlgebra.TensorSpectrum.AdditiveCone.Interval -/
/-!
# Reconstruction of one rational variable

The compatibility conditions produced by eliminating one variable from a finite
system of affine inequalities suffice to reconstruct that variable over `ℚ`.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

/-- The one-variable reconstruction step of Fourier--Motzkin elimination.
Zero coefficients require a nonnegative constant, and each positive/negative
pair requires a nonnegative elimination combination. These conditions suffice
for a rational solution to every original inequality. -/
theorem exists_nonneg_affine_of_pairwise {ι : Type*} [Fintype ι]
    (a b : ι → ℚ)
    (hzero : ∀ i, a i = 0 → 0 ≤ b i)
    (hpair : ∀ i j, 0 < a i → a j < 0 →
      0 ≤ (-a j) * b i + a i * b j) :
    ∃ x : ℚ, ∀ i, 0 ≤ a i * x + b i := by
  classical
  let P : Finset ι := Finset.univ.filter (fun i => 0 < a i)
  by_cases hP : P.Nonempty
  · obtain ⟨p, hpP, hmax⟩ := P.exists_max_image (fun i => -b i / a i) hP
    have hp : 0 < a p := (Finset.mem_filter.mp hpP).2
    have hpx : a p * (-b p / a p) = -b p :=
      mul_div_cancel₀ _ (ne_of_gt hp)
    refine ⟨-b p / a p, ?_⟩
    intro i
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have hprod : 0 ≤ a p * (a i * (-b p / a p) + b i) := by
        calc
          0 ≤ (-a i) * b p + a p * b i := hpair p i hp hi
          _ = a i * (a p * (-b p / a p)) + a p * b i := by
            rw [hpx]
            ring
          _ = a p * (a i * (-b p / a p) + b i) := by ring
      exact nonneg_of_mul_nonneg_right hprod hp
    · simpa [hi] using hzero i hi
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hbound : -b i ≤ a i * (-b p / a p) :=
        (div_le_iff₀' hi).mp (hmax i hiP)
      linarith only [hbound]
  · have hnonpos : ∀ i, a i ≤ 0 := by
      intro i
      apply le_of_not_gt
      intro hi
      exact hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let N : Finset ι := Finset.univ.filter (fun i => a i < 0)
    by_cases hN : N.Nonempty
    · obtain ⟨n, hnN, hmin⟩ := N.exists_min_image (fun i => -b i / a i) hN
      refine ⟨-b n / a n, ?_⟩
      intro i
      by_cases hi : a i < 0
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hbound : -b i ≤ a i * (-b n / a n) :=
          (le_div_iff_of_neg' hi).mp (hmin i hiN)
        linarith only [hbound]
      · have hi0 : a i = 0 := le_antisymm (hnonpos i) (le_of_not_gt hi)
        simpa [hi0] using hzero i hi0
    · refine ⟨0, ?_⟩
      intro i
      have hnonneg : 0 ≤ a i := by
        apply le_of_not_gt
        intro hi
        exact hN ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hi0 : a i = 0 := le_antisymm (hnonpos i) hnonneg
      simpa using hzero i hi0

end OAI.LinearAlgebra.TensorSpectrum


