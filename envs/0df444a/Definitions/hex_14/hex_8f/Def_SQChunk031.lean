-- Prove2me | Definitions.hex_14.hex_8f.Def_SQChunk031
-- name    : SQChunk031
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:10:12.815009+00:00
-- url     : https://prove2.me/theorems/148f83d0-d04c-5b45-bd98-3fc3b47345cb
-- title:
--   Squareexp chunk 31
-- statement:
--   Chunk 31 of squareexp definition chain after SQChunk030. Predecessor SQChunk030 job 3dd3edbd PUBLISHED theorem 4de1be86-5a0f-5605-9c39-282a89048377 this run (harvest-run105-job-3dd3edbd.json asserted; posted run104 PENDING); chunk_31.metadata STAGED-READY sandbox lake build OK sha==gate FULL64; L1 import Definitions.Def_SQChunk023, L3 ..030; 0 bans incl comments; stripped name SQChunk031.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_31.lean (gate run105).

import Definitions.hex_ec.hex_9d.Def_SQChunk023
import Definitions.hex_41.hex_12.Def_SQChunk029
import Definitions.hex_4d.hex_e1.Def_SQChunk030
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Multiset.AddSub
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Tensor.Semiring -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# The semiring of actual finite tensors

Every law is obtained from an explicit coordinate relabeling. The quotient
identifies mutual restriction, not numerical ranks or an abstract tensor model.
-/

open OAI.MatrixMultiplication.Foundation
open OAI.LinearAlgebra.MatrixExponent.Integral.Upper.CoefficientTensor
open scoped NNReal

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

noncomputable instance : Add TensorClass where
  add A B := Quotient.liftOn₂ A B
    (fun a b => ofTensor (blockSum a.coeff b.coeff)) (by
      intro a b a' b' ha hb
      exact ofTensor_eq (ha.1.blockSum hb.1) (ha.2.blockSum hb.2))

noncomputable instance : Mul TensorClass where
  mul A B := Quotient.liftOn₂ A B
    (fun a b => ofTensor (Tensor.product a.coeff b.coeff)) (by
      intro a b a' b' ha hb
      exact ofTensor_eq (ha.1.product hb.1) (ha.2.product hb.2))

def emptyTensor : Tensor O Empty Empty Empty := fun x => nomatch x
def unitTensor : Tensor O PUnit.{1} PUnit.{1} PUnit.{1} := fun _ _ _ => 1

noncomputable instance : Zero TensorClass := ⟨ofTensor emptyTensor⟩
noncomputable instance : One TensorClass := ⟨ofTensor unitTensor⟩

theorem ofTensor_add {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor O X Y Z) (S : Tensor O U V W) :
    ofTensor T + ofTensor S = ofTensor (blockSum T S) := by
  apply ofTensor_eq
  · exact (TensorRep.ofTensor_restricts T).blockSum (TensorRep.ofTensor_restricts S)
  · exact (TensorRep.restricts_ofTensor T).blockSum (TensorRep.restricts_ofTensor S)

theorem ofTensor_mul {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : Tensor O X Y Z) (S : Tensor O U V W) :
    ofTensor T * ofTensor S = ofTensor (Tensor.product T S) := by
  apply ofTensor_eq
  · exact (TensorRep.ofTensor_restricts T).product (TensorRep.ofTensor_restricts S)
  · exact (TensorRep.restricts_ofTensor T).product (TensorRep.restricts_ofTensor S)

private theorem add_comm_aux (A B : TensorClass) : A + B = B + A := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change ofRep a + ofRep b = ofRep b + ofRep a
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_add, ofTensor_add]
      have heq : Tensor.pullback (Equiv.sumComm _ _) (Equiv.sumComm _ _)
          (Equiv.sumComm _ _) (blockSum b.coeff a.coeff) = blockSum a.coeff b.coeff := by
        funext x y z
        rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rfl
      rw [← heq]
      exact ofTensor_pullback_equiv _ _ _ _

private theorem add_assoc_aux (A B C : TensorClass) : (A + B) + C = A + (B + C) := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change (ofRep a + ofRep b) + ofRep c = ofRep a + (ofRep b + ofRep c)
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_add]
        have heq : Tensor.pullback (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
            (Equiv.sumAssoc _ _ _) (blockSum a.coeff (blockSum b.coeff c.coeff)) =
            blockSum (blockSum a.coeff b.coeff) c.coeff := by
          funext x y z
          rcases x with (x | x) | x <;> rcases y with (y | y) | y <;>
            rcases z with (z | z) | z <;> rfl
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

private theorem zero_add_aux (A : TensorClass) : 0 + A = A := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 + ofRep a = ofRep a
    rw [← ofTensor_coeff a]
    change ofTensor emptyTensor + ofTensor a.coeff = _
    rw [ofTensor_add]
    have heq : Tensor.pullback (Equiv.emptySum Empty _) (Equiv.emptySum Empty _)
        (Equiv.emptySum Empty _) a.coeff = blockSum emptyTensor a.coeff := by
      funext x y z
      rcases x with x | x
      · exact x.elim
      rcases y with y | y
      · exact y.elim
      rcases z with z | z
      · exact z.elim
      rfl
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

private theorem mul_comm_aux (A B : TensorClass) : A * B = B * A := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change ofRep a * ofRep b = ofRep b * ofRep a
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_mul, ofTensor_mul]
      have heq : Tensor.pullback (Equiv.prodComm _ _) (Equiv.prodComm _ _)
          (Equiv.prodComm _ _) (Tensor.product b.coeff a.coeff) =
          Tensor.product a.coeff b.coeff := by
        funext x y z
        exact mul_comm _ _
      rw [← heq]
      exact ofTensor_pullback_equiv _ _ _ _

private theorem mul_assoc_aux (A B C : TensorClass) : (A * B) * C = A * (B * C) := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change (ofRep a * ofRep b) * ofRep c = ofRep a * (ofRep b * ofRep c)
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_mul]
        have heq : Tensor.pullback (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
            (Equiv.prodAssoc _ _ _) (Tensor.product a.coeff (Tensor.product b.coeff c.coeff)) =
            Tensor.product (Tensor.product a.coeff b.coeff) c.coeff := by
          funext x y z
          exact (mul_assoc _ _ _).symm
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

private theorem one_mul_aux (A : TensorClass) : 1 * A = A := by
  induction A using Quotient.inductionOn with | h a =>
    change 1 * ofRep a = ofRep a
    rw [← ofTensor_coeff a]
    change ofTensor unitTensor * ofTensor a.coeff = _
    rw [ofTensor_mul]
    have heq : Tensor.pullback (Equiv.punitProd _) (Equiv.punitProd _)
        (Equiv.punitProd _) a.coeff = Tensor.product unitTensor a.coeff := by
      funext x y z
      exact (one_mul _).symm
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

private theorem zero_mul_aux (A : TensorClass) : 0 * A = 0 := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 * ofRep a = 0
    rw [← ofTensor_coeff a]
    change ofTensor emptyTensor * ofTensor a.coeff = ofTensor emptyTensor
    rw [ofTensor_mul]
    apply ofTensor_eq
    · refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
      funext x
      exact x.elim
    · refine ⟨fun x => x.1.elim, fun y => y.1.elim, fun z => z.1.elim, ?_⟩
      funext x
      exact x.1.elim

private theorem left_distrib_aux (A B C : TensorClass) : A * (B + C) = A * B + A * C := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        change ofRep a * (ofRep b + ofRep c) = ofRep a * ofRep b + ofRep a * ofRep c
        rw [← ofTensor_coeff a, ← ofTensor_coeff b, ← ofTensor_coeff c]
        simp only [ofTensor_add, ofTensor_mul]
        have heq : Tensor.pullback (Equiv.prodSumDistrib _ _ _) (Equiv.prodSumDistrib _ _ _)
            (Equiv.prodSumDistrib _ _ _)
            (blockSum (Tensor.product a.coeff b.coeff) (Tensor.product a.coeff c.coeff)) =
            Tensor.product a.coeff (blockSum b.coeff c.coeff) := by
          funext x y z
          rcases x with ⟨x, x'⟩
          rcases y with ⟨y, y'⟩
          rcases z with ⟨z, z'⟩
          rcases x' with x' | x' <;> rcases y' with y' | y' <;> rcases z' with z' | z' <;>
            simp [Tensor.pullback, Tensor.product, blockSum, Equiv.prodSumDistrib]
        rw [← heq]
        exact ofTensor_pullback_equiv _ _ _ _

noncomputable instance : CommSemiring TensorClass where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  nsmul := nsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  add_assoc := add_assoc_aux
  add_comm := add_comm_aux
  zero_add := zero_add_aux
  add_zero A := by rw [add_comm_aux]; exact zero_add_aux A
  mul_assoc := mul_assoc_aux
  mul_comm := mul_comm_aux
  one_mul := one_mul_aux
  mul_one A := by rw [mul_comm_aux]; exact one_mul_aux A
  zero_mul := zero_mul_aux
  mul_zero A := by rw [mul_comm_aux]; exact zero_mul_aux A
  left_distrib := left_distrib_aux
  right_distrib A B C := by
    rw [mul_comm_aux, left_distrib_aux, mul_comm_aux C A, mul_comm_aux C B]

theorem add_mono {A B C D : TensorClass} (hAB : A ≤ B) (hCD : C ≤ D) :
    A + C ≤ B + D := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        induction D using Quotient.inductionOn with | h d =>
          exact TensorRep.Restricts.ofTensor (hAB.blockSum hCD)

theorem mul_mono {A B C D : TensorClass} (hAB : A ≤ B) (hCD : C ≤ D) :
    A * C ≤ B * D := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      induction C using Quotient.inductionOn with | h c =>
        induction D using Quotient.inductionOn with | h d =>
          exact TensorRep.Restricts.ofTensor (hAB.product hCD)

theorem zero_le (A : TensorClass) : 0 ≤ A := by
  induction A using Quotient.inductionOn with | h a =>
    change 0 ≤ ofRep a
    rw [← ofTensor_coeff a]
    apply ofTensor_le
    refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
    funext x
    exact x.elim

/-- Normalized additive multiplicative monotone quantities on actual tensor
classes. This definition asserts no existence theorem. -/
structure Character where
  toHom : TensorClass →+* ℝ≥0
  monotone' : Monotone toHom

noncomputable instance : CoeFun Character (fun _ => TensorClass → ℝ≥0) := ⟨fun f => f.toHom⟩

@[simp] theorem Character.map_zero (f : Character) : f 0 = 0 := f.toHom.map_zero
@[simp] theorem Character.map_one (f : Character) : f 1 = 1 := f.toHom.map_one
@[simp] theorem Character.map_add (f : Character) (A B : TensorClass) :
    f (A + B) = f A + f B := f.toHom.map_add A B
@[simp] theorem Character.map_mul (f : Character) (A B : TensorClass) :
    f (A * B) = f A * f B := f.toHom.map_mul A B

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Tensor.Matrix -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# Square matrix tensors in the restriction semiring

Dimension comparisons and multiplication are witnessed by the actual coordinate
maps. The cubic rank bound uses the ordinary sum over the three matrix indices.
-/

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper
namespace CoefficientTensor

/-- Injective index maps preserve all three shared-index equalities of a matrix
tensor, including its zero coefficients. -/
theorem matrixCoefficients_pullback_injective
    {K A B C X Y Z : Type*} [CommSemiring K]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (a : X → A) (b : Y → B) (c : Z → C)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c) :
    Tensor.pullback (Prod.map a b) (Prod.map b c) (Prod.map c a)
      (Tensor.matrixCoefficients (K := K) A B C) =
      Tensor.matrixCoefficients (K := K) X Y Z := by
  funext x y z
  change (if b x.2 = b y.1 ∧ c y.2 = c z.1 ∧ a z.2 = a x.1 then (1 : K) else 0) =
    if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0
  simp only [ha.eq_iff, hb.eq_iff, hc.eq_iff]

/-- Pair the row indices and column indices separately, then enumerate each
pair by the standard equivalence with `Fin (n * m)`. -/
def squareProductCoordinates (n m : ℕ) :
    ((Fin n × Fin n) × (Fin m × Fin m)) ≃ (Fin (n * m) × Fin (n * m)) where
  toFun p := (finProdFinEquiv (p.1.1, p.2.1), finProdFinEquiv (p.1.2, p.2.2))
  invFun p :=
    ((((finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm p.1).1,
        ((finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm p.2).1),
      (((finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm p.1).2,
        ((finProdFinEquiv : Fin n × Fin m ≃ Fin (n * m)).symm p.2).2))
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, ⟨u, v⟩⟩
    simp only [Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨i, j⟩
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- The product of two square matrix tensors is the larger square tensor under
an explicit bijective relabeling of each local coordinate space. -/
theorem square_product_pullback (n m : ℕ) :
    Tensor.pullback (squareProductCoordinates n m) (squareProductCoordinates n m)
      (squareProductCoordinates n m) (Upper.matrixTensor (n * m) (n * m) (n * m)) =
      Tensor.product (Upper.matrixTensor n n n) (Upper.matrixTensor m m m) := by
  let e : (Fin n × Fin m) ≃ Fin (n * m) := finProdFinEquiv
  have he := matrixCoefficients_pullback_injective (K := O) e e e
    e.injective e.injective e.injective
  funext x y z
  let x' : (Fin n × Fin m) × (Fin n × Fin m) := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  let y' : (Fin n × Fin m) × (Fin n × Fin m) := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  let z' : (Fin n × Fin m) × (Fin n × Fin m) := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  calc
    _ = Tensor.matrixCoefficients (K := O) (Fin n × Fin m) (Fin n × Fin m)
        (Fin n × Fin m) x' y' z' := congrFun (congrFun (congrFun he x') y') z'
    _ = _ := (Tensor.matrixCoefficients_product (K := O) x' y' z').symm

/-- Taking the first `n` indices in each matrix direction is an actual local
restriction of the larger matrix multiplication tensor. -/
theorem square_restricts_of_le {n m : ℕ} (h : n ≤ m) :
    Restricts (Upper.matrixTensor m m m) (Upper.matrixTensor n n n) := by
  let e : Fin n → Fin m := fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun k : Fin m => k.val) hij
  have hr := Restricts.pullback (Upper.matrixTensor m m m)
    (Prod.map e e) (Prod.map e e) (Prod.map e e)
  have hp := matrixCoefficients_pullback_injective (K := O) e e e he he he
  change Tensor.pullback (Prod.map e e) (Prod.map e e) (Prod.map e e)
    (Upper.matrixTensor m m m) = Upper.matrixTensor n n n at hp
  rwa [hp] at hr

/-- The usual cubic tensor decomposition, with one term for each triple of
matrix indices rather than one term for each ambient coefficient. -/
theorem square_rankAtMost_cubic (n : ℕ) :
    Tensor.RankAtMost (Upper.matrixTensor n n n) (n ^ 3) := by
  let a : (Fin n × Fin n × Fin n) → (Fin n × Fin n) → O :=
    fun p x => if p.1 = x.1 ∧ p.2.1 = x.2 then 1 else 0
  let b : (Fin n × Fin n × Fin n) → (Fin n × Fin n) → O :=
    fun p y => if p.2.1 = y.1 ∧ p.2.2 = y.2 then 1 else 0
  let c : (Fin n × Fin n × Fin n) → (Fin n × Fin n) → O :=
    fun p z => if p.2.2 = z.1 ∧ z.2 = p.1 then 1 else 0
  have hr := Tensor.rankAtMost_sum_rankOne a b c
  have heq : (fun x y z => ∑ p, Tensor.rankOne (a p) (b p) (c p) x y z) =
      Upper.matrixTensor n n n := by
    funext x y z
    rw [Finset.sum_eq_single (x.1, x.2, y.2)]
    · by_cases hxy : x.2 = y.1 <;> by_cases hyz : y.2 = z.1 <;>
        by_cases hzx : z.2 = x.1 <;>
          simp [a, b, c, Tensor.rankOne, Upper.matrixTensor, Tensor.matrixCoefficients, hxy, hyz, hzx]
    · intro p hp hne
      by_cases hi : p.1 = x.1
      · by_cases hj : p.2.1 = x.2
        · by_cases hk : p.2.2 = y.2
          · exact (hne (Prod.ext hi (Prod.ext hj hk))).elim
          · simp [a, b, c, Tensor.rankOne, hk]
        · simp [a, b, c, Tensor.rankOne, hj]
      · simp [a, b, c, Tensor.rankOne, hi]
    · simp
  rw [heq] at hr
  simpa [Fintype.card_prod, Fintype.card_fin, pow_succ, mul_assoc] using hr

end CoefficientTensor

namespace TensorClass

/-- The class of the actual `n` by `n` matrix multiplication tensor. -/
noncomputable def square (n : ℕ) : TensorClass :=
  ofTensor (Upper.matrixTensor n n n)

theorem square_mul (n m : ℕ) : square n * square m = square (n * m) := by
  unfold square
  rw [ofTensor_mul, ← CoefficientTensor.square_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

theorem square_mono {n m : ℕ} (h : n ≤ m) : square n ≤ square m :=
  ofTensor_le (CoefficientTensor.square_restricts_of_le h)

@[simp] theorem square_one : square 1 = 1 := by
  let e : (Fin 1 × Fin 1) ≃ PUnit :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => (0, 0)
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _ }
  have heq : Tensor.pullback e e e unitTensor = Upper.matrixTensor 1 1 1 := by
    funext x y z
    have h₁ : x.2 = y.1 := Subsingleton.elim _ _
    have h₂ : y.2 = z.1 := Subsingleton.elim _ _
    have h₃ : z.2 = x.1 := Subsingleton.elim _ _
    simp [Tensor.pullback, unitTensor, Upper.matrixTensor, Tensor.matrixCoefficients, h₁, h₂, h₃]
  change ofTensor (Upper.matrixTensor 1 1 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ e e e

theorem square_pow (n j : ℕ) : square (n ^ j) = square n ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← square_mul, ih, pow_succ]

/-- The rank here is the least size of an actual rank-one decomposition. -/
theorem rank_square_le (n : ℕ) : rank (square n) ≤ n ^ 3 := by
  rw [square, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr
    (CoefficientTensor.square_rankAtMost_cubic n)

theorem square_rank_upper (n : ℕ) : rank (square n) ≤ n ^ 3 := rank_square_le n

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Tensor.RankOrder -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# Rank bounds and the concrete tensor order

Natural numbers in the quotient semiring are precisely the diagonal tensors.
These lemmas connect ordinary finite decompositions to the order used by states.
-/

open OAI.MatrixMultiplication.Foundation
open OAI.LinearAlgebra.MatrixExponent.Integral.Upper.CoefficientTensor

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

theorem ofTensor_zero {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] :
    ofTensor (0 : Tensor O X Y Z) = 0 := by
  change ofTensor (0 : Tensor O X Y Z) = ofTensor emptyTensor
  apply ofTensor_eq
  · refine ⟨fun x => x.elim, fun y => y.elim, fun z => z.elim, ?_⟩
    funext x
    exact x.elim
  · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    funext x y z
    simp [Tensor.restrict]

theorem natCast_eq_ofTensor_natTensor (n : ℕ) :
    (n : TensorClass) = ofTensor (natTensor n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, ofTensor_natTensor_zero]
    exact ofTensor_zero.symm
  | succ n ih =>
    rw [Nat.cast_succ, ih, ofTensor_natTensor_add n 1, ← ofTensor_add,
      ofTensor_natTensor_one]
    rfl

theorem rank_add_le (A B : TensorClass) : rank (A + B) ≤ rank A + rank B := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change rank (ofRep a + ofRep b) ≤ rank (ofRep a) + rank (ofRep b)
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_add]
      simp only [rank_ofTensor]
      exact CoefficientTensor.rank_blockSum_le _ _

theorem rank_mul_le (A B : TensorClass) : rank (A * B) ≤ rank A * rank B := by
  induction A using Quotient.inductionOn with | h a =>
    induction B using Quotient.inductionOn with | h b =>
      change rank (ofRep a * ofRep b) ≤ rank (ofRep a) * rank (ofRep b)
      rw [← ofTensor_coeff a, ← ofTensor_coeff b, ofTensor_mul]
      simp only [rank_ofTensor]
      exact CoefficientTensor.rank_product_le _ _

theorem le_rank_natCast (A : TensorClass) : A ≤ (rank A : TensorClass) := by
  induction A using Quotient.inductionOn with | h a =>
    change ofRep a ≤ (rank (ofRep a) : TensorClass)
    rw [← ofTensor_coeff a, rank_ofTensor, natCast_eq_ofTensor_natTensor]
    exact ofTensor_le ((rankAtMost_iff_natTensor_restricts _ _).mp
      (CoefficientTensor.rank_spec a.coeff))

theorem rank_eq_zero_iff (A : TensorClass) : rank A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hle := le_rank_natCast A
    rw [h, Nat.cast_zero] at hle
    exact le_antisymm hle (zero_le A)
  · rintro rfl
    change rank (ofTensor emptyTensor) = 0
    rw [rank_ofTensor, CoefficientTensor.rank_eq_zero_iff]
    funext x
    exact x.elim

theorem mul_le_rank_mul (z x : TensorClass) : z * x ≤ (rank x : TensorClass) * z := by
  rw [mul_comm (rank x : TensorClass) z]
  exact mul_mono (le_refl z) (le_rank_natCast x)

@[simp] theorem Character.map_natCast (f : Character) (n : ℕ) : f n = n :=
  _root_.map_natCast f.toHom n

theorem Character.le_rank (f : Character) (A : TensorClass) : f A ≤ rank A := by
  have h := f.monotone' (le_rank_natCast A)
  simpa only [Character.map_natCast] using h

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Character.Dots -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# The three auxiliary pairings as actual tensor classes

The singleton leg is named in each pairing. Dimension comparisons select
coordinates, multiplication pairs coordinates, and the product of the three
orientations is the square matrix multiplication tensor.
-/

open scoped BigOperators
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper
namespace CoefficientTensor

def dotXCoeff (n : ℕ) : Tensor O Unit (Fin n) (Fin n) :=
  fun _ y z => if y = z then 1 else 0

def dotYCoeff (n : ℕ) : Tensor O (Fin n) Unit (Fin n) :=
  fun x _ z => if x = z then 1 else 0

def dotZCoeff (n : ℕ) : Tensor O (Fin n) (Fin n) Unit :=
  fun x y _ => if x = y then 1 else 0

theorem dotX_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotXCoeff n) (dotXCoeff m) := by
  have hp := Restricts.pullback (dotXCoeff n) id (Fin.castLE h) (Fin.castLE h)
  have heq : Tensor.pullback id (Fin.castLE h) (Fin.castLE h) (dotXCoeff n) =
      dotXCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotXCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotY_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotYCoeff n) (dotYCoeff m) := by
  have hp := Restricts.pullback (dotYCoeff n) (Fin.castLE h) id (Fin.castLE h)
  have heq : Tensor.pullback (Fin.castLE h) id (Fin.castLE h) (dotYCoeff n) =
      dotYCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotYCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotZ_restricts_of_le {m n : ℕ} (h : m ≤ n) :
    Restricts (dotZCoeff n) (dotZCoeff m) := by
  have hp := Restricts.pullback (dotZCoeff n) (Fin.castLE h) (Fin.castLE h) id
  have heq : Tensor.pullback (Fin.castLE h) (Fin.castLE h) id (dotZCoeff n) =
      dotZCoeff m := by
    funext x y z
    simp [Tensor.pullback, dotZCoeff, Fin.ext_iff]
  rwa [heq] at hp

theorem dotX_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotXCoeff n) n := by
  refine ⟨fun _ _ => 1, fun i y => if i = y then 1 else 0,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  simp [dotXCoeff, Tensor.rankOne, mul_ite, eq_comm]

theorem dotY_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotYCoeff n) n := by
  refine ⟨fun i x => if i = x then 1 else 0, fun _ _ => 1,
    fun i z => if i = z then 1 else 0, ?_⟩
  funext x y z
  simp [dotYCoeff, Tensor.rankOne, mul_ite, eq_comm]

theorem dotZ_rankAtMost (n : ℕ) : Tensor.RankAtMost (dotZCoeff n) n := by
  refine ⟨fun i x => if i = x then 1 else 0,
    fun i y => if i = y then 1 else 0, fun _ _ => 1, ?_⟩
  funext x y z
  simp [dotZCoeff, Tensor.rankOne, mul_ite, eq_comm]

def dotUnitProduct : (Unit × Unit) ≃ Unit where
  toFun _ := ()
  invFun _ := ((), ())
  left_inv x := by rcases x with ⟨⟨⟩, ⟨⟩⟩; rfl
  right_inv x := by cases x; rfl

theorem dotX_product_pullback (m n : ℕ) :
    Tensor.pullback dotUnitProduct
      (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)) finProdFinEquiv
      (dotXCoeff (m * n)) = Tensor.product (dotXCoeff m) (dotXCoeff n) := by
  funext x y z
  rcases y with ⟨y₁, y₂⟩
  rcases z with ⟨z₁, z₂⟩
  by_cases h₁ : y₁ = z₁ <;> by_cases h₂ : y₂ = z₂ <;>
    simp [Tensor.pullback, dotXCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

theorem dotY_product_pullback (m n : ℕ) :
    Tensor.pullback (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n))
      dotUnitProduct finProdFinEquiv (dotYCoeff (m * n)) =
      Tensor.product (dotYCoeff m) (dotYCoeff n) := by
  funext x y z
  rcases x with ⟨x₁, x₂⟩
  rcases z with ⟨z₁, z₂⟩
  by_cases h₁ : x₁ = z₁ <;> by_cases h₂ : x₂ = z₂ <;>
    simp [Tensor.pullback, dotYCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

theorem dotZ_product_pullback (m n : ℕ) :
    Tensor.pullback (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n))
      finProdFinEquiv dotUnitProduct (dotZCoeff (m * n)) =
      Tensor.product (dotZCoeff m) (dotZCoeff n) := by
  funext x y z
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;>
    simp [Tensor.pullback, dotZCoeff, Tensor.product, Prod.mk.injEq, h₁, h₂]

/-- The two nonsingleton coordinates on the first leg become row and column. -/
def dotTripleX (n : ℕ) : ((Unit × Fin n) × Fin n) ≃ (Fin n × Fin n) where
  toFun x := (x.1.2, x.2)
  invFun x := (((), x.1), x.2)
  left_inv x := by rcases x with ⟨⟨⟨⟩, i⟩, j⟩; rfl
  right_inv x := by cases x; rfl

/-- The middle leg pairs the second index with the third. -/
def dotTripleY (n : ℕ) : ((Fin n × Unit) × Fin n) ≃ (Fin n × Fin n) where
  toFun y := (y.2, y.1.1)
  invFun y := ((y.2, ()), y.1)
  left_inv y := by rcases y with ⟨⟨i, ⟨⟩⟩, j⟩; rfl
  right_inv y := by cases y; rfl

/-- The final leg pairs the third index with the first. -/
def dotTripleZ (n : ℕ) : ((Fin n × Fin n) × Unit) ≃ (Fin n × Fin n) where
  toFun z := z.1
  invFun z := (z, ())
  left_inv z := by rcases z with ⟨⟨i, j⟩, ⟨⟩⟩; rfl
  right_inv z := rfl

theorem dotTriple_pullback (n : ℕ) :
    Tensor.pullback (dotTripleX n) (dotTripleY n) (dotTripleZ n)
      (Upper.matrixTensor n n n) =
      Tensor.product (Tensor.product (dotXCoeff n) (dotYCoeff n)) (dotZCoeff n) := by
  funext x y z
  by_cases hx : x.1.2 = z.1.2 <;>
    by_cases hy : y.1.1 = z.1.1 <;>
    by_cases hz : x.2 = y.2 <;>
    simp [Tensor.pullback, Upper.matrixTensor, Tensor.matrixCoefficients, Tensor.product,
      dotTripleX, dotTripleY, dotTripleZ, dotXCoeff, dotYCoeff, dotZCoeff,
      hx, hy, hz, eq_comm]

end CoefficientTensor

namespace TensorClass

noncomputable def dotX (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotXCoeff n)
noncomputable def dotY (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotYCoeff n)
noncomputable def dotZ (n : ℕ) : TensorClass := ofTensor (CoefficientTensor.dotZCoeff n)

theorem dotX_mono {m n : ℕ} (h : m ≤ n) : dotX m ≤ dotX n :=
  ofTensor_le (CoefficientTensor.dotX_restricts_of_le h)

theorem dotY_mono {m n : ℕ} (h : m ≤ n) : dotY m ≤ dotY n :=
  ofTensor_le (CoefficientTensor.dotY_restricts_of_le h)

theorem dotZ_mono {m n : ℕ} (h : m ≤ n) : dotZ m ≤ dotZ n :=
  ofTensor_le (CoefficientTensor.dotZ_restricts_of_le h)

theorem rank_dotX_le (n : ℕ) : rank (dotX n) ≤ n := by
  rw [dotX, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotX_rankAtMost n)

theorem rank_dotY_le (n : ℕ) : rank (dotY n) ≤ n := by
  rw [dotY, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotY_rankAtMost n)

theorem rank_dotZ_le (n : ℕ) : rank (dotZ n) ≤ n := by
  rw [dotZ, rank_ofTensor]
  exact (CoefficientTensor.rank_le_iff _ _).mpr (CoefficientTensor.dotZ_rankAtMost n)

theorem dotX_mul (m n : ℕ) : dotX m * dotX n = dotX (m * n) := by
  unfold dotX
  rw [ofTensor_mul, ← CoefficientTensor.dotX_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

theorem dotY_mul (m n : ℕ) : dotY m * dotY n = dotY (m * n) := by
  unfold dotY
  rw [ofTensor_mul, ← CoefficientTensor.dotY_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

theorem dotZ_mul (m n : ℕ) : dotZ m * dotZ n = dotZ (m * n) := by
  unfold dotZ
  rw [ofTensor_mul, ← CoefficientTensor.dotZ_product_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

@[simp] theorem dotX_one : dotX 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback u e e unitTensor = CoefficientTensor.dotXCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotXCoeff, Subsingleton.elim y z]
  change ofTensor (CoefficientTensor.dotXCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ u e e

@[simp] theorem dotY_one : dotY 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback e u e unitTensor = CoefficientTensor.dotYCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotYCoeff, Subsingleton.elim x z]
  change ofTensor (CoefficientTensor.dotYCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ e u e

@[simp] theorem dotZ_one : dotZ 1 = 1 := by
  let u : Unit ≃ PUnit := Equiv.ofUnique _ _
  let e : Fin 1 ≃ PUnit := Equiv.ofUnique _ _
  have heq : Tensor.pullback e e u unitTensor = CoefficientTensor.dotZCoeff 1 := by
    funext x y z
    simp [Tensor.pullback, unitTensor, CoefficientTensor.dotZCoeff, Subsingleton.elim x y]
  change ofTensor (CoefficientTensor.dotZCoeff 1) = ofTensor unitTensor
  rw [← heq]
  exact ofTensor_pullback_equiv _ e e u

theorem one_le_dotX {n : ℕ} (hn : 0 < n) : 1 ≤ dotX n := by
  simpa only [dotX_one] using dotX_mono (Nat.succ_le_iff.mpr hn)

theorem one_le_dotY {n : ℕ} (hn : 0 < n) : 1 ≤ dotY n := by
  simpa only [dotY_one] using dotY_mono (Nat.succ_le_iff.mpr hn)

theorem one_le_dotZ {n : ℕ} (hn : 0 < n) : 1 ≤ dotZ n := by
  simpa only [dotZ_one] using dotZ_mono (Nat.succ_le_iff.mpr hn)

theorem dotX_mul_dotY_mul_dotZ (n : ℕ) : dotX n * dotY n * dotZ n = square n := by
  unfold dotX dotY dotZ square
  rw [ofTensor_mul, ofTensor_mul, ← CoefficientTensor.dotTriple_pullback]
  exact ofTensor_pullback_equiv _ _ _ _

namespace Character

theorem dotX_le (f : Character) (n : ℕ) : f (dotX n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotX_le n))

theorem dotY_le (f : Character) (n : ℕ) : f (dotY n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotY_le n))

theorem dotZ_le (f : Character) (n : ℕ) : f (dotZ n) ≤ n :=
  (f.le_rank _).trans (Nat.cast_le.mpr (rank_dotZ_le n))

theorem one_le_dotX (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotX n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotX hn)

theorem one_le_dotY (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotY n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotY hn)

theorem one_le_dotZ (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f (dotZ n) := by
  simpa only [map_one] using f.monotone' (TensorClass.one_le_dotZ hn)

noncomputable def dotXValue (f : Character) (n : ℕ) : ℝ := f (dotX n)
noncomputable def dotYValue (f : Character) (n : ℕ) : ℝ := f (dotY n)
noncomputable def dotZValue (f : Character) (n : ℕ) : ℝ := f (dotZ n)

theorem dotXValue_nonneg (f : Character) (n : ℕ) : 0 ≤ f.dotXValue n :=
  (f (dotX n)).coe_nonneg

theorem dotYValue_nonneg (f : Character) (n : ℕ) : 0 ≤ f.dotYValue n :=
  (f (dotY n)).coe_nonneg

theorem dotZValue_nonneg (f : Character) (n : ℕ) : 0 ≤ f.dotZValue n :=
  (f (dotZ n)).coe_nonneg

theorem dotXValue_le (f : Character) (n : ℕ) : f.dotXValue n ≤ n := by
  exact_mod_cast f.dotX_le n

theorem dotYValue_le (f : Character) (n : ℕ) : f.dotYValue n ≤ n := by
  exact_mod_cast f.dotY_le n

theorem dotZValue_le (f : Character) (n : ℕ) : f.dotZValue n ≤ n := by
  exact_mod_cast f.dotZ_le n

theorem one_le_dotXValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotXValue n := by
  exact_mod_cast f.one_le_dotX hn

theorem one_le_dotYValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotYValue n := by
  exact_mod_cast f.one_le_dotY hn

theorem one_le_dotZValue (f : Character) {n : ℕ} (hn : 0 < n) : 1 ≤ f.dotZValue n := by
  exact_mod_cast f.one_le_dotZ hn

theorem dotXValue_mono (f : Character) : Monotone f.dotXValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotX_mono h)

theorem dotYValue_mono (f : Character) : Monotone f.dotYValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotY_mono h)

theorem dotZValue_mono (f : Character) : Monotone f.dotZValue := by
  intro m n h
  exact_mod_cast f.monotone' (TensorClass.dotZ_mono h)

theorem dotXValue_mul (f : Character) (m n : ℕ) :
    f.dotXValue (m * n) = f.dotXValue m * f.dotXValue n := by
  simp only [dotXValue, ← dotX_mul, map_mul, NNReal.coe_mul]

theorem dotYValue_mul (f : Character) (m n : ℕ) :
    f.dotYValue (m * n) = f.dotYValue m * f.dotYValue n := by
  simp only [dotYValue, ← dotY_mul, map_mul, NNReal.coe_mul]

theorem dotZValue_mul (f : Character) (m n : ℕ) :
    f.dotZValue (m * n) = f.dotZValue m * f.dotZValue n := by
  simp only [dotZValue, ← dotZ_mul, map_mul, NNReal.coe_mul]

@[simp] theorem dotXValue_one (f : Character) : f.dotXValue 1 = 1 := by
  simp [dotXValue]

@[simp] theorem dotYValue_one (f : Character) : f.dotYValue 1 = 1 := by
  simp [dotYValue]

@[simp] theorem dotZValue_one (f : Character) : f.dotZValue 1 = 1 := by
  simp [dotZValue]

theorem dotValues_product (f : Character) (n : ℕ) :
    f.dotXValue n * f.dotYValue n * f.dotZValue n = f (square n) := by
  simp only [dotXValue, dotYValue, dotZValue, ← NNReal.coe_mul, ← map_mul,
    dotX_mul_dotY_mul_dotZ]

end Character

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Character.Permutations -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

/-!
# Permuting the three actual tensor legs

The two adjacent swaps act on coefficient arrays and on their actual local
restriction witnesses. Their quotient actions preserve the semiring operations.
The six induced characters therefore remain normalized restriction-monotone
characters; their six values form a multiset invariant under either swap.
-/

noncomputable section

open scoped BigOperators NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper
namespace CoefficientTensor

variable {X Y Z U V W : Type*}

def swapXY (T : Tensor O X Y Z) : Tensor O Y X Z := fun y x z => T x y z
def swapYZ (T : Tensor O X Y Z) : Tensor O X Z Y := fun x z y => T x y z

theorem Restricts.swapXY [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor O X Y Z} {S : Tensor O U V W} (h : Restricts T S) :
    Restricts (swapXY T) (swapXY S) := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨b, a, c, ?_⟩
  funext y x z
  simp only [CoefficientTensor.swapXY, Tensor.restrict]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem Restricts.swapYZ [Fintype X] [Fintype Y] [Fintype Z]
    {T : Tensor O X Y Z} {S : Tensor O U V W} (h : Restricts T S) :
    Restricts (swapYZ T) (swapYZ S) := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨a, c, b, ?_⟩
  funext x z y
  simp only [CoefficientTensor.swapYZ, Tensor.restrict]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem swapXY_blockSum (T : Tensor O X Y Z) (S : Tensor O U V W) :
    swapXY (blockSum T S) = blockSum (swapXY T) (swapXY S) := by
  funext x y z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rfl

theorem swapYZ_blockSum (T : Tensor O X Y Z) (S : Tensor O U V W) :
    swapYZ (blockSum T S) = blockSum (swapYZ T) (swapYZ S) := by
  funext x y z
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;> rfl

theorem swapXY_product (T : Tensor O X Y Z) (S : Tensor O U V W) :
    swapXY (Tensor.product T S) = Tensor.product (swapXY T) (swapXY S) := rfl

theorem swapYZ_product (T : Tensor O X Y Z) (S : Tensor O U V W) :
    swapYZ (Tensor.product T S) = Tensor.product (swapYZ T) (swapYZ S) := rfl

end CoefficientTensor

namespace TensorRep

def swapXY (T : TensorRep) : TensorRep where
  xDim := T.yDim
  yDim := T.xDim
  zDim := T.zDim
  coeff := CoefficientTensor.swapXY T.coeff

def swapYZ (T : TensorRep) : TensorRep where
  xDim := T.xDim
  yDim := T.zDim
  zDim := T.yDim
  coeff := CoefficientTensor.swapYZ T.coeff

theorem Restricts.swapXY {T S : TensorRep} (h : Restricts T S) :
    Restricts (swapXY T) (swapXY S) := CoefficientTensor.Restricts.swapXY h

theorem Restricts.swapYZ {T S : TensorRep} (h : Restricts T S) :
    Restricts (swapYZ T) (swapYZ S) := CoefficientTensor.Restricts.swapYZ h

end TensorRep

namespace TensorClass

def swapXY : TensorClass → TensorClass :=
  Quotient.map TensorRep.swapXY (fun _ _ h => ⟨h.1.swapXY, h.2.swapXY⟩)

def swapYZ : TensorClass → TensorClass :=
  Quotient.map TensorRep.swapYZ (fun _ _ h => ⟨h.1.swapYZ, h.2.swapYZ⟩)

@[simp] theorem swapXY_ofTensor {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor O X Y Z) :
    swapXY (ofTensor T) = ofTensor (CoefficientTensor.swapXY T) := rfl

@[simp] theorem swapYZ_ofTensor {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor O X Y Z) :
    swapYZ (ofTensor T) = ofTensor (CoefficientTensor.swapYZ T) := rfl

@[simp] theorem swapXY_swapXY (T : TensorClass) : swapXY (swapXY T) = T := by
  induction T using Quotient.inductionOn with | h T => rfl

@[simp] theorem swapYZ_swapYZ (T : TensorClass) : swapYZ (swapYZ T) = T := by
  induction T using Quotient.inductionOn with | h T => rfl

theorem swap_braid (T : TensorClass) :
    swapXY (swapYZ (swapXY T)) = swapYZ (swapXY (swapYZ T)) := by
  induction T using Quotient.inductionOn with | h T => rfl

theorem swapXY_mono : Monotone swapXY := by
  intro A B h
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.swapXY h

theorem swapYZ_mono : Monotone swapYZ := by
  intro A B h
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      exact TensorRep.Restricts.swapYZ h

@[simp] theorem swapXY_zero : swapXY (0 : TensorClass) = 0 := by
  change swapXY (ofTensor emptyTensor) = ofTensor emptyTensor
  rw [swapXY_ofTensor]
  congr 1
  funext x
  exact x.elim

@[simp] theorem swapYZ_zero : swapYZ (0 : TensorClass) = 0 := by
  change swapYZ (ofTensor emptyTensor) = ofTensor emptyTensor
  rw [swapYZ_ofTensor]
  congr 1
  funext x
  exact x.elim

@[simp] theorem swapXY_one : swapXY (1 : TensorClass) = 1 := rfl
@[simp] theorem swapYZ_one : swapYZ (1 : TensorClass) = 1 := rfl

@[simp] theorem swapXY_add (A B : TensorClass) : swapXY (A + B) = swapXY A + swapXY B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      change swapXY (ofRep A + ofRep B) = swapXY (ofRep A) + swapXY (ofRep B)
      rw [← ofTensor_coeff A, ← ofTensor_coeff B]
      simp only [ofTensor_add, swapXY_ofTensor, CoefficientTensor.swapXY_blockSum]

@[simp] theorem swapYZ_add (A B : TensorClass) : swapYZ (A + B) = swapYZ A + swapYZ B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      change swapYZ (ofRep A + ofRep B) = swapYZ (ofRep A) + swapYZ (ofRep B)
      rw [← ofTensor_coeff A, ← ofTensor_coeff B]
      simp only [ofTensor_add, swapYZ_ofTensor, CoefficientTensor.swapYZ_blockSum]

@[simp] theorem swapXY_mul (A B : TensorClass) : swapXY (A * B) = swapXY A * swapXY B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      change swapXY (ofRep A * ofRep B) = swapXY (ofRep A) * swapXY (ofRep B)
      rw [← ofTensor_coeff A, ← ofTensor_coeff B]
      simp only [ofTensor_mul, swapXY_ofTensor, CoefficientTensor.swapXY_product]

@[simp] theorem swapYZ_mul (A B : TensorClass) : swapYZ (A * B) = swapYZ A * swapYZ B := by
  induction A using Quotient.inductionOn with | h A =>
    induction B using Quotient.inductionOn with | h B =>
      change swapYZ (ofRep A * ofRep B) = swapYZ (ofRep A) * swapYZ (ofRep B)
      rw [← ofTensor_coeff A, ← ofTensor_coeff B]
      simp only [ofTensor_mul, swapYZ_ofTensor, CoefficientTensor.swapYZ_product]

def swapXYHom : TensorClass →+* TensorClass where
  toFun := swapXY
  map_zero' := swapXY_zero
  map_one' := swapXY_one
  map_add' := swapXY_add
  map_mul' := swapXY_mul

def swapYZHom : TensorClass →+* TensorClass where
  toFun := swapYZ
  map_zero' := swapYZ_zero
  map_one' := swapYZ_one
  map_add' := swapYZ_add
  map_mul' := swapYZ_mul

/-- All six permutations, in the order `id, XY, YZ, XY·YZ, YZ·XY, XY·YZ·XY`. -/
def permuteHom : Fin 6 → TensorClass →+* TensorClass :=
  ![RingHom.id _, swapXYHom, swapYZHom, swapXYHom.comp swapYZHom,
    swapYZHom.comp swapXYHom, swapXYHom.comp (swapYZHom.comp swapXYHom)]

def permute (i : Fin 6) (T : TensorClass) : TensorClass := permuteHom i T

theorem permute_mono (i : Fin 6) : Monotone (permute i) := by
  fin_cases i
  · exact monotone_id
  · exact swapXY_mono
  · exact swapYZ_mono
  · exact swapXY_mono.comp swapYZ_mono
  · exact swapYZ_mono.comp swapXY_mono
  · exact swapXY_mono.comp (swapYZ_mono.comp swapXY_mono)

/-- Composing an actual tensor character with any of the six leg permutations
again gives a normalized monotone semiring character. -/
def Character.permuted (f : Character) (i : Fin 6) : Character where
  toHom := f.toHom.comp (permuteHom i)
  monotone' := f.monotone'.comp (permute_mono i)

@[simp] theorem Character.permuted_apply (f : Character) (i : Fin 6) (T : TensorClass) :
    f.permuted i T = f (permute i T) := rfl

/-- Right multiplication of the six leg permutations by the first swap. -/
def permuteSwapXY : Fin 6 ≃ Fin 6 where
  toFun := ![1, 0, 4, 5, 2, 3]
  invFun := ![1, 0, 4, 5, 2, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Right multiplication of the six leg permutations by the second swap. -/
def permuteSwapYZ : Fin 6 ≃ Fin 6 where
  toFun := ![2, 3, 0, 1, 5, 4]
  invFun := ![2, 3, 0, 1, 5, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem permute_swapXY (i : Fin 6) (T : TensorClass) :
    permute i (swapXY T) = permute (permuteSwapXY i) T := by
  fin_cases i <;>
    simp [permute, permuteHom, permuteSwapXY, swapXYHom, swapYZHom]

theorem permute_swapYZ (i : Fin 6) (T : TensorClass) :
    permute i (swapYZ T) = permute (permuteSwapYZ i) T := by
  fin_cases i <;>
    simp [permute, permuteHom, permuteSwapYZ, swapXYHom, swapYZHom, swap_braid]

theorem Character.permuted_swapXY (f : Character) (i : Fin 6) (T : TensorClass) :
    f.permuted i (swapXY T) = f.permuted (permuteSwapXY i) T := by
  simp only [Character.permuted_apply, permute_swapXY]

theorem Character.permuted_swapYZ (f : Character) (i : Fin 6) (T : TensorClass) :
    f.permuted i (swapYZ T) = f.permuted (permuteSwapYZ i) T := by
  simp only [Character.permuted_apply, permute_swapYZ]

/-- Multiplicities are retained even when different permutations have equal
character values. -/
def Character.sixValues (f : Character) (T : TensorClass) : Multiset ℝ≥0 :=
  {f T} + {f (swapXY T)} + {f (swapYZ T)} +
    {f (swapXY (swapYZ T))} + {f (swapYZ (swapXY T))} +
    {f (swapXY (swapYZ (swapXY T)))}

theorem Character.sixValues_swapXY (f : Character) (T : TensorClass) :
    f.sixValues (swapXY T) = f.sixValues T := by
  simp only [Character.sixValues, swapXY_swapXY]
  ac_rfl

theorem Character.sixValues_swapYZ (f : Character) (T : TensorClass) :
    f.sixValues (swapYZ T) = f.sixValues T := by
  have hfour : swapXY (swapYZ (swapXY (swapYZ T))) = swapYZ (swapXY T) := by
    rw [swap_braid, swapYZ_swapYZ]
  rw [Character.sixValues, hfour]
  simp only [Character.sixValues, swapYZ_swapYZ, ← swap_braid]
  ac_rfl

/-- Swapping the two polynomial inputs is a literal coefficient reindexing. -/
theorem swapXY_polynomialTensor (a b : ℕ) :
    swapXY (ofTensor (polynomialTensor a b)) = ofTensor (polynomialTensor b a) := by
  rw [swapXY_ofTensor]
  let e : Fin (a + b - 1) ≃ Fin (b + a - 1) := finCongr (by omega)
  have h : CoefficientTensor.swapXY (polynomialTensor a b) =
      Tensor.pullback (Equiv.refl _) (Equiv.refl _) e (polynomialTensor b a) := by
    funext j i k
    simp [CoefficientTensor.swapXY, Tensor.pullback, polynomialTensor, e, Nat.add_comm]
  rw [h]
  exact ofTensor_pullback_equiv _ _ _ _

theorem Character.sixValues_polynomialTensor_swap (f : Character) (a b : ℕ) :
    f.sixValues (ofTensor (polynomialTensor a b)) =
      f.sixValues (ofTensor (polynomialTensor b a)) := by
  rw [← swapXY_polynomialTensor a b, f.sixValues_swapXY]

@[simp] theorem swapXY_dotX (n : ℕ) : swapXY (dotX n) = dotY n := by
  rw [dotX, swapXY_ofTensor]
  rfl

@[simp] theorem swapXY_dotY (n : ℕ) : swapXY (dotY n) = dotX n := by
  rw [← swapXY_dotX, swapXY_swapXY]

@[simp] theorem swapXY_dotZ (n : ℕ) : swapXY (dotZ n) = dotZ n := by
  rw [dotZ, swapXY_ofTensor]
  congr 1
  funext x y z
  simp [CoefficientTensor.swapXY, CoefficientTensor.dotZCoeff, eq_comm]

@[simp] theorem swapYZ_dotX (n : ℕ) : swapYZ (dotX n) = dotX n := by
  rw [dotX, swapYZ_ofTensor]
  congr 1
  funext x y z
  simp [CoefficientTensor.swapYZ, CoefficientTensor.dotXCoeff, eq_comm]

@[simp] theorem swapYZ_dotY (n : ℕ) : swapYZ (dotY n) = dotZ n := by
  rw [dotY, swapYZ_ofTensor]
  rfl

@[simp] theorem swapYZ_dotZ (n : ℕ) : swapYZ (dotZ n) = dotY n := by
  rw [← swapYZ_dotY, swapYZ_swapYZ]

@[simp] theorem swapXY_square (n : ℕ) : swapXY (square n) = square n := by
  rw [← dotX_mul_dotY_mul_dotZ]
  simp only [swapXY_mul, swapXY_dotX, swapXY_dotY, swapXY_dotZ]
  ac_rfl

@[simp] theorem swapYZ_square (n : ℕ) : swapYZ (square n) = square n := by
  rw [← dotX_mul_dotY_mul_dotZ]
  simp only [swapYZ_mul, swapYZ_dotX, swapYZ_dotY, swapYZ_dotZ]
  ac_rfl

@[simp] theorem permute_square (i : Fin 6) (n : ℕ) : permute i (square n) = square n := by
  fin_cases i <;>
    simp [permute, permuteHom, swapXYHom, swapYZHom]

@[simp] theorem Character.permuted_square (f : Character) (i : Fin 6) (n : ℕ) :
    f.permuted i (square n) = f (square n) := by
  rw [Character.permuted_apply, permute_square]

/-- Each of the three singleton-leg orientations occurs exactly twice among
the first-leg pairings evaluated by the six permuted characters. -/
theorem Character.permuted_dotX (f : Character) (i : Fin 6) (n : ℕ) :
    f.permuted i (dotX n) = ![f (dotX n), f (dotY n), f (dotX n),
      f (dotY n), f (dotZ n), f (dotZ n)] i := by
  fin_cases i <;>
    simp [Character.permuted_apply, permute, permuteHom, swapXYHom, swapYZHom]

theorem Character.sixValues_dotX (f : Character) (n : ℕ) :
    f.sixValues (dotX n) =
      ({f (dotX n)} + {f (dotY n)} + {f (dotZ n)}) +
      ({f (dotX n)} + {f (dotY n)} + {f (dotZ n)}) := by
  simp only [Character.sixValues, swapXY_dotX, swapYZ_dotX, swapYZ_dotY, swapXY_dotZ]
  ac_rfl

end TensorClass
end OAI.LinearAlgebra.MatrixExponent.Integral.Upper

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Integral.Upper.Tensor.Powers -/
open OAI.LinearAlgebra.MatrixExponent.Integral OAI.LinearAlgebra.TensorSpectrum

noncomputable section

/-!
# Tensor powers and full repeated direct sums in the quotient

These bridges preserve the actual coefficient tensors used by interpolation.
-/

open scoped BigOperators NNReal
open OAI.MatrixMultiplication.Foundation

namespace OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass

private def finSuccFunctions (n : ℕ) (X : Type*) :
    (Fin (n + 1) → X) ≃ X × (Fin n → X) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨x, f⟩
    rfl

theorem ofTensor_power {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor O X Y Z) (n : ℕ) :
    ofTensor (Tensor.power T n) = (ofTensor T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change ofTensor (Tensor.power T 0) = ofTensor unitTensor
    have heq : Tensor.pullback (Equiv.ofUnique (Fin 0 → X) PUnit)
        (Equiv.ofUnique (Fin 0 → Y) PUnit) (Equiv.ofUnique (Fin 0 → Z) PUnit)
        unitTensor = Tensor.power T 0 := by
      funext x y z
      simp [Tensor.pullback, Tensor.power, unitTensor]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _
  | succ n ih =>
    rw [pow_succ', ← ih, ofTensor_mul]
    have heq : Tensor.pullback (finSuccFunctions n X) (finSuccFunctions n Y)
        (finSuccFunctions n Z) (Tensor.product T (Tensor.power T n)) =
        Tensor.power T (n + 1) := by
      funext x y z
      simp [Tensor.pullback, Tensor.product, Tensor.power, finSuccFunctions,
        Fin.prod_univ_succ]
    rw [← heq]
    exact ofTensor_pullback_equiv _ _ _ _

theorem ofTensor_directSum_const {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : Tensor O X Y Z) (n : ℕ) :
    ofTensor (Tensor.directSum (fun _ : Fin n => T)) =
      (n : TensorClass) * ofTensor T := by
  rw [natCast_eq_ofTensor_natTensor, ofTensor_mul]
  congr 1
  funext x y z
  simp only [Tensor.directSum, Tensor.product, CoefficientTensor.natTensor]
  split_ifs <;> simp

theorem Character.map_power_tensor (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor O X Y Z) (n : ℕ) :
    f (ofTensor (Tensor.power T n)) = (f (ofTensor T)) ^ n := by
  rw [ofTensor_power]
  exact f.toHom.map_pow _ _

theorem Character.map_directSum_const (f : Character) {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor O X Y Z) (n : ℕ) :
    f (ofTensor (Tensor.directSum (fun _ : Fin n => T))) =
      (n : ℝ≥0) * f (ofTensor T) := by
  rw [ofTensor_directSum_const, Character.map_mul, Character.map_natCast]

end OAI.LinearAlgebra.MatrixExponent.Integral.Upper.TensorClass


