-- Prove2me | Definitions.hex_37.hex_6d.Def_NCTBatch090
-- name    : NCTBatch090
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:25:04.097483+00:00
-- url     : https://prove2.me/theorems/376d403f-bf7d-5519-b368-43900250ef68
-- title:
--   Ancilla extensions and the answer layout of a proof system
-- statement:
--   The tensor product strategy can be extended by a separate register on each side. The proof system places answers in five disjoint blocks so that the formulas describing each local check use the intended coordinates.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/SAT/ArrayProg.lean
--   Companion modules in the same revision include MIPRE.Foundations.TensorExpand, MIPRE.Foundations.SampledGame, MIPRE.Foundations.SAT.PcpBlocks, MIPRE.Foundations.SAT.FmlProg.

import Mathlib.Algebra.MvPolynomial.Variables
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_5a.hex_f1.Def_NCTBatch079
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_6e.hex_54.Def_NCTBatch083
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_9b.hex_64.Def_NCTBatch078

/- MIPRE.Foundations.TensorExpand -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The ancilla extension of a tensor-product model

The extension of the tensor-product model of `ξ` on `ℂ^{dA × dB}` by registers `α` and `β` in
the vector `e` (`BipartiteModel.expand`) is the tensor-product model of the expanded vector
`expVec e ξ` on `ℂ^{(α × dA) × (β × dB)}`, the register first: its block matrices of matrices are
the matrices on the products of the indices (`Matrix.comp`), and its `ℓ²` sum of copies of
`ℂ^{dA × dB}` is `ℂ^{(α × dA) × (β × dB)}` (`BipartiteModel.tensorExpand`, carrying the state
exactly). This is the bridge between the register model of `MIPRE/Foundations/Introspection/
RegisterModel.lean`, in which the introspection analysis is stated, and the matrix states
`MIPRE.Introspection.registerState I ξ = expVec (registerEPR I) ξ` of the tensor-product proof and
of the Pauli basis test.
-/

noncomputable section

namespace MIPRE

open scoped InnerProductSpace Kronecker
open Matrix OperatorMatrix

namespace BipartiteModel

variable {dA dB α β : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The flattening of `ℂ^{dA × dB} ⊗ ℂ^{α × β}` onto `ℂ^{(α × dA) × (β × dB)}`. -/
def flattenIsometry (ξ : dA × dB → ℂ) (e : α × β → ℂ) :
    ((tensor ξ).expand e).H →ₗᵢ[ℂ] (tensor (expVec e ξ)).H :=
  (amplReindex (H := ℂ) (Equiv.prodProdProdComm α dA β dB)).comp
    ((amplUncurry (ι := α × β) (κ := dA × dB) (H := ℂ)).comp ((tensor ξ).ampl e).toLinearIsometry)

theorem flattenIsometry_apply (ξ : dA × dB → ℂ) (e : α × β → ℂ) (v : ((tensor ξ).expand e).H)
    (q : (α × dA) × (β × dB)) :
    WithLp.ofLp (flattenIsometry ξ e v) q =
      WithLp.ofLp ((tensor ξ).ampl e v (q.1.1, q.2.1)) (q.1.2, q.2.2) := rfl

/-- The action of the tensor-product model's matrices, entrywise. -/
theorem tensor_π_apply {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    (v : N × N' → ℂ) (T : Matrix (N × N') (N × N') ℂ) (w : (tensor v).H) (i : N × N') :
    WithLp.ofLp ((tensor v).π T w) i = ∑ j, T i j * WithLp.ofLp w j :=
  rfl

/-- The Hilbert space of the tensor-product model is `ℂ^{dA × dB}`. -/
def euclid {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    (v : N × N' → ℂ) : (tensor v).H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (N × N') :=
  LinearIsometryEquiv.refl ℂ _

/-- The components of a sum of vectors of the tensor-product model. -/
theorem tensor_ofLp_sum {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N']
    (v : N × N' → ℂ) {ι : Type*} (s : Finset ι) (f : ι → (tensor v).H) (i : N × N') :
    WithLp.ofLp ((∑ a ∈ s, f a : (tensor v).H)) i = ∑ a ∈ s, WithLp.ofLp (f a) i := by
  show WithLp.ofLp (euclid v (∑ a ∈ s, f a : (tensor v).H)) i = _
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  rfl

/-- **The extension of a tensor-product model is the tensor-product model of the expanded
vector**: a local isometry carrying the state to the state, the players' block matrices of
matrices read as matrices on the products of the indices. -/
def tensorExpand (ξ : dA × dB → ℂ) (e : α × β → ℂ) :
    LocalIsometry ((tensor ξ).expand e) (tensor (expVec e ξ)) where
  W := flattenIsometry ξ e
  ΦA := compHom
  ΦB := compHom
  intertwineA X v := by
    refine PiLp.ext fun q => ?_
    show WithLp.ofLp ((tensor (expVec e ξ)).π ((tensor (expVec e ξ)).πA (compHom X))
      (flattenIsometry ξ e v)) q = WithLp.ofLp (flattenIsometry ξ e
        (((tensor ξ).expand e).π (((tensor ξ).expand e).πA X) v)) q
    rw [tensor_π_apply, tensor_πA, flattenIsometry_apply, expand_π_πA_apply, tensor_ofLp_sum]
    simp only [tensor_π_apply, tensor_πA, flattenIsometry_apply, aOp, kroneckerMap_apply,
      compHom_apply, one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Prod.ext_iff,
      ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  intertwineB Y v := by
    refine PiLp.ext fun q => ?_
    show WithLp.ofLp ((tensor (expVec e ξ)).π ((tensor (expVec e ξ)).πB (compHom Y))
      (flattenIsometry ξ e v)) q = WithLp.ofLp (flattenIsometry ξ e
        (((tensor ξ).expand e).π (((tensor ξ).expand e).πB Y) v)) q
    rw [tensor_π_apply, tensor_πB, flattenIsometry_apply, expand_π_πB_apply, tensor_ofLp_sum]
    simp only [tensor_π_apply, tensor_πB, flattenIsometry_apply, bOp, kroneckerMap_apply,
      compHom_apply, one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Prod.ext_iff,
      ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]

theorem tensorExpand_W_ψ (ξ : dA × dB → ℂ) (e : α × β → ℂ) :
    (tensorExpand ξ e).W ((tensor ξ).expand e).ψ = (tensor (expVec e ξ)).ψ := by
  refine PiLp.ext fun q => ?_
  show WithLp.ofLp (flattenIsometry ξ e ((tensor ξ).expand e).ψ) q = expVec e ξ q
  rw [flattenIsometry_apply, expand_ψ_apply]
  rfl

@[simp]
theorem tensorExpand_ΦA (ξ : dA × dB → ℂ) (e : α × β → ℂ) (X : Matrix α α (Matrix dA dA ℂ)) :
    (tensorExpand ξ e).ΦA X = compHom X := rfl

@[simp]
theorem tensorExpand_ΦB (ξ : dA × dB → ℂ) (e : α × β → ℂ) (Y : Matrix β β (Matrix dB dB ℂ)) :
    (tensorExpand ξ e).ΦB Y = compHom Y := rfl

/-! ## The inverse of the flattening -/

/-- Matrices on the products of the indices as block matrices of matrices (`Matrix.comp`
inverted), as a `⋆`-homomorphism. -/
def compSymmHom {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] :
    Matrix (α × dA) (α × dA) R →⋆ₙₐ[ℂ] Matrix α α (Matrix dA dA R) where
  toFun X := (comp α α dA dA R).symm X
  map_smul' c X := by
    ext a a' h h'
    rfl
  map_zero' := by
    ext a a' h h'
    rfl
  map_add' X Y := by
    ext a a' h h'
    rfl
  map_mul' X Y := ((compRingEquiv α dA R).symm.map_mul X Y)
  map_star' X := by
    ext a a' h h'
    rfl

omit [DecidableEq dA] [DecidableEq α] in
@[simp]
theorem compSymmHom_apply {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (X : Matrix (α × dA) (α × dA) R) (a a' : α) (h h' : dA) :
    compSymmHom X a a' h h' = X (a, h) (a', h') := rfl

omit [DecidableEq dA] [DecidableEq α] in
theorem compHom_compSymmHom {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (X : Matrix (α × dA) (α × dA) R) : compHom (compSymmHom X) = X := by
  ext p q
  rfl

/-- The inverse of the flattening. -/
def unflattenIsometry (ξ : dA × dB → ℂ) (e : α × β → ℂ) :
    (tensor (expVec e ξ)).H →ₗᵢ[ℂ] ((tensor ξ).expand e).H :=
  ((tensor ξ).ampl e).symm.toLinearIsometry.comp
    ((amplCurry (ι := α × β) (κ := dA × dB) (H := ℂ)).comp
      (amplReindex (H := ℂ) (Equiv.prodProdProdComm α dA β dB).symm))

theorem flattenIsometry_unflattenIsometry (ξ : dA × dB → ℂ) (e : α × β → ℂ)
    (v : (tensor (expVec e ξ)).H) : flattenIsometry ξ e (unflattenIsometry ξ e v) = v := by
  refine PiLp.ext fun q => ?_
  rfl

/-- **The tensor-product model of an expanded vector is the extension of the tensor-product
model**: the inverse of `tensorExpand`. -/
def tensorUnexpand (ξ : dA × dB → ℂ) (e : α × β → ℂ) :
    LocalIsometry (tensor (expVec e ξ)) ((tensor ξ).expand e) :=
  (tensorExpand ξ e).symm (unflattenIsometry ξ e) (flattenIsometry_unflattenIsometry ξ e)
    compSymmHom compHom_compSymmHom compSymmHom compHom_compSymmHom

theorem tensorUnexpand_W_ψ (ξ : dA × dB → ℂ) (e : α × β → ℂ) :
    (tensorUnexpand ξ e).W (tensor (expVec e ξ)).ψ = ((tensor ξ).expand e).ψ :=
  LocalIsometry.symm_W_ψ _ _ _ _ _ _ _ (tensorExpand_W_ψ ξ e)

@[simp]
theorem tensorUnexpand_ΦA (ξ : dA × dB → ℂ) (e : α × β → ℂ) (X : Matrix (α × dA) (α × dA) ℂ) :
    (tensorUnexpand ξ e).ΦA X = compSymmHom X := rfl

@[simp]
theorem tensorUnexpand_ΦB (ξ : dA × dB → ℂ) (e : α × β → ℂ) (Y : Matrix (β × dB) (β × dB) ℂ) :
    (tensorUnexpand ξ e).ΦB Y = compSymmHom Y := rfl

omit [DecidableEq α] in
/-- A register operator acting as `P ⊗ 1` on the flat space is `smulKron 1 P` in blocks. -/
theorem compSymmHom_kronecker_one (P : Matrix α α ℂ) :
    compSymmHom (P ⊗ₖ (1 : Matrix dA dA ℂ)) = smulKron (1 : Matrix dA dA ℂ) P := by
  ext a a' h h'
  simp only [compSymmHom_apply, kroneckerMap_apply, smulKron_apply, Matrix.smul_apply,
    smul_eq_mul]

end BipartiteModel

/-! ## Local isometries of tensor-product models given by matrices -/

section MatrixIsometry

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **A matrix with orthonormal columns as an isometry** of the Euclidean spaces. -/
def matrixIsometry (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    EuclideanSpace ℂ n →ₗᵢ[ℂ] EuclideanSpace ℂ m where
  toLinearMap := (Matrix.toEuclideanLin V)
  norm_map' v := by
    obtain ⟨v⟩ := v
    show ‖evec (V *ᵥ v)‖ = ‖evec v‖
    exact norm_evec_mulVec_eq hV v

/-- **Conjugation by a matrix with orthonormal columns**, `X ↦ V X Vᴴ`, a `⋆`-homomorphism. -/
def conjHom (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) : Matrix n n ℂ →⋆ₙₐ[ℂ] Matrix m m ℂ where
  toFun X := V * X * Vᴴ
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, MonoidHom.id_apply]
  map_zero' := by simp only [Matrix.mul_zero, Matrix.zero_mul]
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_mul' X Y := by
    show V * (X * Y) * Vᴴ = V * X * Vᴴ * (V * Y * Vᴴ)
    calc V * (X * Y) * Vᴴ = V * X * (Vᴴ * V) * Y * Vᴴ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = V * X * Vᴴ * (V * Y * Vᴴ) := by simp only [Matrix.mul_assoc]
  map_star' X := by
    show V * star X * Vᴴ = star (V * X * Vᴴ)
    simp only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]

omit [DecidableEq m] in
@[simp]
theorem conjHom_apply (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (X : Matrix n n ℂ) :
    conjHom V hV X = V * X * Vᴴ := rfl

end MatrixIsometry

namespace BipartiteModel

variable {dA dB R S : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

/-- **The local isometry of two tensor-product models given by matrix isometries** `V_A` and
`V_B`: the space moved by `V_A ⊗ V_B`, the players' operators by `X ↦ V_A X V_Aᴴ` and
`Y ↦ V_B Y V_Bᴴ`. The states of the two models play no part. -/
def tensorIsometry (ψ : dA × dB → ℂ) (ψ' : R × S → ℂ) (VA : Matrix R dA ℂ) (VB : Matrix S dB ℂ)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) : LocalIsometry (tensor ψ) (tensor ψ') where
  W := matrixIsometry (VA ⊗ₖ VB) (by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, hB, one_kronecker_one])
  ΦA := conjHom VA hA
  ΦB := conjHom VB hB
  intertwineA X v := by
    refine PiLp.ext fun q => ?_
    show WithLp.ofLp ((tensor ψ').π (aOp (VA * X * VAᴴ)) (matrixIsometry (VA ⊗ₖ VB) _ v)) q =
      WithLp.ofLp (matrixIsometry (VA ⊗ₖ VB) _ ((tensor ψ).π (aOp X) v)) q
    have h : aOp (VA * X * VAᴴ) * (VA ⊗ₖ VB) = (VA ⊗ₖ VB) * aOp X := by
      calc aOp (VA * X * VAᴴ) * (VA ⊗ₖ VB) = (VA * X * VAᴴ * VA) ⊗ₖ ((1 : Matrix S S ℂ) * VB) :=
            (Matrix.mul_kronecker_mul _ _ _ _).symm
        _ = (VA * X) ⊗ₖ (VB * (1 : Matrix dB dB ℂ)) := by
            rw [Matrix.mul_assoc (VA * X), hA, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
        _ = (VA ⊗ₖ VB) * aOp X := Matrix.mul_kronecker_mul _ _ _ _
    show (aOp (VA * X * VAᴴ) *ᵥ ((VA ⊗ₖ VB) *ᵥ WithLp.ofLp v)) q =
      ((VA ⊗ₖ VB) *ᵥ (aOp X *ᵥ WithLp.ofLp v)) q
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrFun (congrArg (· *ᵥ WithLp.ofLp v) h) q
  intertwineB Y v := by
    refine PiLp.ext fun q => ?_
    have h : bOp (VB * Y * VBᴴ) * (VA ⊗ₖ VB) = (VA ⊗ₖ VB) * bOp Y := by
      calc bOp (VB * Y * VBᴴ) * (VA ⊗ₖ VB) = ((1 : Matrix R R ℂ) * VA) ⊗ₖ (VB * Y * VBᴴ * VB) :=
            (Matrix.mul_kronecker_mul _ _ _ _).symm
        _ = (VA * (1 : Matrix dA dA ℂ)) ⊗ₖ (VB * Y) := by
            rw [Matrix.mul_assoc (VB * Y), hB, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
        _ = (VA ⊗ₖ VB) * bOp Y := Matrix.mul_kronecker_mul _ _ _ _
    show (bOp (VB * Y * VBᴴ) *ᵥ ((VA ⊗ₖ VB) *ᵥ WithLp.ofLp v)) q =
      ((VA ⊗ₖ VB) *ᵥ (bOp Y *ᵥ WithLp.ofLp v)) q
    rw [mulVec_mulVec, mulVec_mulVec]
    exact congrFun (congrArg (· *ᵥ WithLp.ofLp v) h) q

theorem tensorIsometry_W (ψ : dA × dB → ℂ) (ψ' : R × S → ℂ) (VA : Matrix R dA ℂ)
    (VB : Matrix S dB ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (v : (tensor ψ).H) :
    WithLp.ofLp ((tensorIsometry ψ ψ' VA VB hA hB).W v) = (VA ⊗ₖ VB) *ᵥ WithLp.ofLp v := rfl

@[simp]
theorem tensorIsometry_ΦA (ψ : dA × dB → ℂ) (ψ' : R × S → ℂ) (VA : Matrix R dA ℂ)
    (VB : Matrix S dB ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (X : Matrix dA dA ℂ) :
    (tensorIsometry ψ ψ' VA VB hA hB).ΦA X = VA * X * VAᴴ := rfl

@[simp]
theorem tensorIsometry_ΦB (ψ : dA × dB → ℂ) (ψ' : R × S → ℂ) (VA : Matrix R dA ℂ)
    (VB : Matrix S dB ℂ) (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) (Y : Matrix dB dB ℂ) :
    (tensorIsometry ψ ψ' VA VB hA hB).ΦB Y = VB * Y * VBᴴ := rfl

end BipartiteModel

end MIPRE

end
end

/- MIPRE.Foundations.SampledGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Games generated from finite uniform samples

Unlike `SeededGame`, the seed and the two question alphabets may differ.
This is needed for typed games, whose seed is an edge and a common vector.
-/

noncomputable section

namespace MIPRE

open Finset Classical

set_option linter.unusedSectionVars false

namespace SampledGame

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

/-- Push forward the uniform law by the two question maps. -/
def dist (qA : S → X) (qB : S → Y) (x : X) (y : Y) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * ∑ s, if (qA s, qB s) = (x, y) then 1 else 0

/-- The sample law is the normalized cardinality of each question pair's fibre. -/
theorem dist_eq_card (qA : S → X) (qB : S → Y) (x : X) (y : Y) :
    dist qA qB x y = ((univ.filter fun s => qA s = x ∧ qB s = y).card : ℝ) / Fintype.card S := by
  simp only [dist, Prod.mk.injEq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  ring

/-- Averages over questions are averages over the common sample. -/
theorem sum_dist_mul (qA : S → X) (qB : S → Y) (f : X → Y → ℝ) :
    ∑ x, ∑ y, dist qA qB x y * f x y = (∑ s, f (qA s) (qB s)) / Fintype.card S := by
  rw [← Fintype.sum_prod_type' fun x y => dist qA qB x y * f x y]
  simp only [dist, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs : ∀ s, (∑ p : X × Y, (if (qA s, qB s) = p then (1 : ℝ) else 0) * f p.1 p.2) =
      f (qA s) (qB s) := by
    intro s
    rw [Finset.sum_eq_single (qA s, qB s)]
    · simp
    · intro p _ hp
      simp [Ne.symm hp]
    · simp
  simp only [hs]
  ring

/-- A uniform sample law is nonnegative. -/
theorem dist_nonneg (qA : S → X) (qB : S → Y) (x : X) (y : Y) : 0 ≤ dist qA qB x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- A nonempty sample space gives a probability distribution. -/
theorem sum_dist [Nonempty S] (qA : S → X) (qB : S → Y) : ∑ x, ∑ y, dist qA qB x y = 1 := by
  have h := sum_dist_mul qA qB (fun _ _ => 1)
  have hc : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [hc] using h

/-- The finite game generated by the question maps and decision predicate. -/
def game [Nonempty S] {A B : Type*} [Fintype A] [Fintype B]
    (qA : S → X) (qB : S → Y) (D : X → Y → A → B → Bool) : Game X Y A B where
  μ := dist qA qB
  μ_nonneg := dist_nonneg qA qB
  μ_sum_one := sum_dist qA qB
  D := D

/-- The failure probability of a strategy is the uniform average of its conditional failures. -/
theorem one_sub_value [Nonempty S] {A B : Type*} [Fintype A] [Fintype B]
    (qA : S → X) (qB : S → Y) (D : X → Y → A → B → Bool)
    (R : TensorProductStrategy (game qA qB D)) :
    1 - R.value = (∑ s, R.failAt (qA s) (qB s)) / Fintype.card S := by
  rw [R.one_sub_value_eq_sum_failAt]
  exact sum_dist_mul qA qB R.failAt

end SampledGame
end MIPRE

end
end

/- MIPRE.Foundations.SAT.PcpBlocks -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-!
# The five disjoint answer blocks of the classical PCP

The answer polynomials have `m` variables; the formula and certificates have
`5*m + 5 + s` variables. This file transports the former into the latter without
losing the individual-degree bound. In particular, the honest constraint has
degree at most seven, rather than the soundness proof's coarse bound of 41.
-/

noncomputable section

namespace MIPRE.SAT

open Finset MvPolynomial LowDegree

namespace PcpParams

/-- The coordinate of an answer bit within the complete PCP point. -/
def blockIndex (P : PcpParams) (i : Fin 5) (j : Fin P.m) : Fin P.m' :=
  ⟨i * P.m + j, by
    have hi := Nat.mul_le_mul_right P.m (Nat.lt_succ_iff.mp i.isLt)
    have hj := j.isLt
    simp only [m']
    omega⟩

/-- The sign coordinates immediately follow the five answer blocks. -/
def signIndex (P : PcpParams) (i : Fin 5) : Fin P.m' :=
  ⟨5 * P.m + i, by have := i.isLt; simp only [m']; omega⟩

theorem blockIndex_injective (P : PcpParams) (i : Fin 5) :
    Function.Injective (P.blockIndex i) := by
  intro j k h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [blockIndex] at this
  omega

theorem blockIndex_eq_imp (P : PcpParams) (i t : Fin 5) (j k : Fin P.m)
    (h : P.blockIndex i j = P.blockIndex t k) : i = t := by
  have hj : j.val < P.m := j.isLt
  have hk : k.val < P.m := k.isLt
  have hv := congrArg Fin.val h
  simp only [blockIndex] at hv
  have hm : j.val = k.val := by
    have := congrArg (fun n => n % P.m) hv
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] using this
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < P.m) (by omega)

theorem signIndex_injective (P : PcpParams) : Function.Injective P.signIndex := by
  intro i t h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [signIndex] at this
  omega

theorem blockIndex_ne_signIndex (P : PcpParams) (i t : Fin 5) (j : Fin P.m) :
    P.blockIndex i j ≠ P.signIndex t := by
  intro h
  have hi := Nat.mul_le_mul_right P.m (Nat.lt_succ_iff.mp i.isLt)
  have hj := j.isLt
  have := congrArg Fin.val h
  simp only [blockIndex, signIndex] at this
  omega

end PcpParams

namespace PcpAlgebra

variable {P : PcpParams} {F : Type*} [Field F]

/-- An answer polynomial, viewed as a polynomial on the complete PCP point. -/
def liftAnswer (i : Fin 5) (g : MvPolynomial (Fin P.m) F) :
    MvPolynomial (Fin P.m') F := rename (P.blockIndex i) g

@[simp] theorem eval_liftAnswer (i : Fin 5) (g : MvPolynomial (Fin P.m) F)
    (z : Fin P.m' → F) : eval z (liftAnswer i g) = eval (P.block i z) g := by
  simp only [liftAnswer, eval_rename]
  rfl

theorem degreeOf_liftAnswer_le (i : Fin 5) (g : MvPolynomial (Fin P.m) F)
    {d : ℕ} (hg : ∀ j, g.degreeOf j ≤ d) (j : Fin P.m') :
    (liftAnswer i g).degreeOf j ≤ d := by
  by_cases h : ∃ k, P.blockIndex i k = j
  · obtain ⟨k, rfl⟩ := h
    rw [liftAnswer, degreeOf_rename_of_injective (P.blockIndex_injective i)]
    exact hg k
  · have hz : (liftAnswer i g).degreeOf j = 0 := by
      by_contra hn
      obtain ⟨k, _, hk⟩ := mem_vars_rename _ g (mem_vars_iff_degreeOf_ne_zero.mpr hn)
      exact h ⟨k, hk⟩
    rw [hz]
    exact Nat.zero_le _

theorem factor_degree_pos (i : Fin 5) (g : MvPolynomial (Fin P.m) F)
    (j : Fin P.m') (h : 0 < (liftAnswer i g - X (P.signIndex i)).degreeOf j) :
    (∃ k, P.blockIndex i k = j) ∨ P.signIndex i = j := by
  by_contra hn
  push Not at hn
  have hz : (liftAnswer i g).degreeOf j = 0 := by
    by_contra hp
    obtain ⟨k, _, hk⟩ := mem_vars_rename _ g (mem_vars_iff_degreeOf_ne_zero.mpr hp)
    exact hn.1 k hk
  have hx : (X (P.signIndex i) : MvPolynomial (Fin P.m') F).degreeOf j = 0 :=
    degreeOf_X_of_ne (Ne.symm hn.2)
  have hb := degreeOf_sub_le j (liftAnswer i g) (X (P.signIndex i))
  rw [hz, hx] at hb
  omega

/-- A coordinate belongs to at most one of the five literal factors. -/
theorem literal_product_degree_le (g : Fin 5 → MvPolynomial (Fin P.m) F)
    (hg : ∀ i j, (g i).degreeOf j ≤ 1) (j : Fin P.m') :
    (∏ i, (liftAnswer i (g i) - X (P.signIndex i))).degreeOf j ≤ 1 := by
  let f : Fin 5 → MvPolynomial (Fin P.m') F := fun i =>
    liftAnswer i (g i) - X (P.signIndex i)
  have hbound (i : Fin 5) : (f i).degreeOf j ≤ 1 := by
    apply (degreeOf_sub_le j _ _).trans
    apply max_le (degreeOf_liftAnswer_le i (g i) (hg i) j)
    by_cases h : j = P.signIndex i
    · simp [h]
    · simp [degreeOf_X_of_ne h]
  have hunique (i t : Fin 5) (hi : 0 < (f i).degreeOf j)
      (ht : 0 < (f t).degreeOf j) : i = t := by
    rcases factor_degree_pos i (g i) j hi with ⟨a, ha⟩ | ha
    · rcases factor_degree_pos t (g t) j ht with ⟨b, hb⟩ | hb
      · exact P.blockIndex_eq_imp i t a b (ha.trans hb.symm)
      · exact (P.blockIndex_ne_signIndex i t a (ha.trans hb.symm)).elim
    · rcases factor_degree_pos t (g t) j ht with ⟨b, hb⟩ | hb
      · exact (P.blockIndex_ne_signIndex t i b (hb.trans ha.symm)).elim
      · exact P.signIndex_injective (ha.trans hb.symm)
  apply (degreeOf_prod_le j univ f).trans
  by_cases h : ∃ i, 0 < (f i).degreeOf j
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hbound i
    · intro t _ hti
      by_contra ht
      exact hti (hunique t i (Nat.pos_of_ne_zero ht) hi)
    · simp
  · push Not at h
    simp only [Nat.le_zero] at h
    simp [h]

/-- The honest constraint has individual degree at most seven. -/
theorem honest_constraint_degree_le (φ : MvPolynomial (Fin P.m') F)
    (g : Fin 5 → MvPolynomial (Fin P.m) F)
    (hφ : ∀ j, φ.degreeOf j ≤ 6) (hg : ∀ i j, (g i).degreeOf j ≤ 1)
    (j : Fin P.m') :
    (constraint φ (fun i => liftAnswer i (g i)) P.signIndex).degreeOf j ≤ 7 :=
  (degreeOf_mul_le j _ _).trans (Nat.add_le_add (hφ j) (literal_product_degree_le g hg j))

/-- The two tests on the point and its claimed field-valued evaluations. -/
def TypedAccepts (φ : MvPolynomial (Fin P.m') F) (z : Fin P.m' → F)
    (ev : (Fin 5 → F) × (Fin (P.m' + 1) → F)) : Prop :=
  ev.2 0 = eval z φ * ∏ i, (ev.1 i - z (P.signIndex i)) ∧
    ev.2 0 = ∑ j, ev.2 j.succ * (z j * (1 - z j))

/-- The typed tests on a proof's evaluations are exactly the polynomial tests. -/
theorem typedAccepts_ev_iff (φ : MvPolynomial (Fin P.m') F) (pf : PcpProof P F)
    (z : Fin P.m' → F) :
    TypedAccepts φ z (pf.ev z) ↔
      Accepts φ (fun i => liftAnswer i (pf.g i)) P.signIndex (pf.c 0)
        (fun j => pf.c j.succ) z := by
  simp [TypedAccepts, Accepts, constraint, zeroCombination, cubeZero, PcpProof.ev]

/-- The honest low-degree PCP, including its degree-seven certificates and its
five prescribed answer polynomials, exists for every satisfying Boolean assignment. -/
theorem exists_proof_of_satisfying_assignment
    (φ : MvPolynomial (Fin P.m') F) (hφdeg : ∀ j, φ.degreeOf j ≤ 6)
    (hφbool : ∀ y : Fin P.m' → Bool, eval (pt y) φ = 0 ∨ eval (pt y) φ = 1)
    (a : Fin 5 → (Fin P.m → Bool) → Bool)
    (hsat : ∀ y : Fin P.m' → Bool, eval (pt y) φ = 1 →
      ∃ i : Fin 5, a i (P.block i y) = y (P.signIndex i)) :
    ∃ pf : PcpProof P F,
      (∀ i, pf.g i = ldEnc (fun x => ofBool (a i x))) ∧
      ∀ z, TypedAccepts φ z (pf.ev z) := by
  let g : Fin 5 → MvPolynomial (Fin P.m) F := fun i => ldEnc (fun x => ofBool (a i x))
  have hg : ∀ i j, (g i).degreeOf j ≤ 1 := fun i => degreeOf_ldEnc_le _
  let c₀ := constraint φ (fun i => liftAnswer i (g i)) P.signIndex
  have hc₀ : ∀ j, c₀.degreeOf j ≤ 7 := honest_constraint_degree_le φ g hφdeg hg
  have hz : ∀ y : Fin P.m' → Bool, eval (pt y) c₀ = 0 := by
    intro y
    simp only [c₀, constraint, map_mul, map_prod, map_sub, eval_X, eval_liftAnswer]
    rcases hφbool y with h | h
    · rw [h, zero_mul]
    · rw [h, one_mul]
      obtain ⟨i, hi⟩ := hsat y h
      apply Finset.prod_eq_zero (mem_univ i)
      have he : P.block i (pt y : Fin P.m' → F) = pt (P.block i y) := rfl
      simp [he, g, hi, pt]
  obtain ⟨c, hc, hd⟩ := exists_zero_basis c₀ hc₀ hz
  let pf : PcpProof P F :=
    { g := g
      c := Fin.cases c₀ c
      degreeOf_g := fun i j => (hg i j).trans (by decide)
      degreeOf_c := by
        intro i
        refine Fin.cases hc₀ (fun j => hd j) i }
  refine ⟨pf, fun _ => rfl, fun z => (typedAccepts_ev_iff φ pf z).mpr ?_⟩
  refine ⟨rfl, ?_⟩
  exact congrArg (eval z) hc

/-- Majority acceptance of any low-degree proof yields a satisfying decoded
five-tuple for every Boolean clause described by the arithmetized formula. -/
theorem decoded_clause_of_majority [Fintype F] [DecidableEq F]
    (φ : MvPolynomial (Fin P.m') F) (hφ : ∀ j, φ.degreeOf j ≤ 6)
    (pf : PcpProof P F) (hq : 82 * P.m' ≤ Fintype.card F)
    (S : Finset (Fin P.m' → F)) (hS : ∀ z ∈ S, TypedAccepts φ z (pf.ev z))
    (hmajority : Fintype.card F ^ P.m' < 2 * S.card)
    (y : Fin P.m' → Bool) (hy : eval (pt y) φ = 1) :
    ∃ i : Fin 5, coded (pf.g i) (P.block i y) = ofBool (y (P.signIndex i)) := by
  obtain ⟨h₀, h₁⟩ := identities_of_majority φ (fun i => liftAnswer i (pf.g i))
    P.signIndex (pf.c 0) (fun j => pf.c j.succ) hφ
    (fun i => degreeOf_liftAnswer_le i (pf.g i) (pf.degreeOf_g i))
    (pf.degreeOf_c 0) (fun j => pf.degreeOf_c j.succ)
    (by change 2 * (P.m' * 41) ≤ Fintype.card F; omega)
    S (fun z hz => (typedAccepts_ev_iff φ pf z).mp (hS z hz)) hmajority
  obtain ⟨i, hi⟩ := clause_satisfied_of_identities φ (fun i => liftAnswer i (pf.g i))
    P.signIndex (fun j => pf.c j.succ) (h₀.symm.trans h₁) y hy
  refine ⟨i, coded_eq_of_eval_eq_ofBool _ _ _ ?_⟩
  have he : P.block i (pt y : Fin P.m' → F) = pt (P.block i y) := rfl
  rw [eval_liftAnswer, he] at hi
  exact hi

end PcpAlgebra

end MIPRE.SAT

end

end

/- MIPRE.Foundations.SAT.FmlProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The formula builders as programs

Every builder of `FmlLib.lean` as a polynomial-time function of the ambient model, with its
`toFun` the builder itself. Nothing here reasons about post-order lists: the encoding of a
formula *is* the encoding of its post-order list (`SizedEncoding Fml`), so the constructors
are appends (`andF`, `orF`, `notF` of `Formula.lean`) and each builder is a `foldl` over a
list, whose Cobham condition is the additivity of `esize` under the constructors
(`esize_and_fml` and friends) (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.SAT

open Cost PolyTimeFun Polynomial

/-! ## The size of a constructed formula -/

theorem esize_and_fml (f g : Fml) : esize (Fml.and f g) = esize f + esize g + 7 := by
  show esize (Fml.and f g).rpn = esize f.rpn + esize g.rpn + 7
  rw [Fml.rpn]
  have h1 := esize_list_append (f.rpn ++ g.rpn) [Fml.Node.and]
  have h2 := esize_list_append f.rpn g.rpn
  have h3 : esize ([Fml.Node.and] : List Fml.Node) = 9 := rfl
  omega

theorem esize_or_fml (f g : Fml) : esize (Fml.or f g) = esize f + esize g + 9 := by
  show esize (Fml.or f g).rpn = esize f.rpn + esize g.rpn + 9
  rw [Fml.rpn]
  have h1 := esize_list_append (f.rpn ++ g.rpn) [Fml.Node.or]
  have h2 := esize_list_append f.rpn g.rpn
  have h3 : esize ([Fml.Node.or] : List Fml.Node) = 11 := rfl
  omega

theorem esize_not_fml (f : Fml) : esize (Fml.not f) = esize f + 12 := by
  show esize (Fml.not f).rpn = esize f.rpn + 12
  rw [Fml.rpn]
  have h1 := esize_list_append f.rpn [Fml.Node.not]
  have h2 : esize ([Fml.Node.not] : List Fml.Node) = 13 := rfl
  omega

/-! ## Folding with a constructor -/

/-- `Fml.andList`. -/
noncomputable def andListP : PolyTimeFun (List Fml) Fml :=
  congr ((foldlAdd Fml.andF (X + C 7) (by
      intro s a
      simp only [Fml.andF_apply, esize_and_fml, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      omega)).comp ((PolyTimeFun.id (List Fml)).pair (const (Fml.const true))))
    Fml.andList fun _ => rfl

@[simp] theorem andListP_apply (l : List Fml) : andListP l = Fml.andList l := rfl

/-- `Fml.orList`. -/
noncomputable def orListP : PolyTimeFun (List Fml) Fml :=
  congr ((foldlAdd Fml.orF (X + C 9) (by
      intro s a
      simp only [Fml.orF_apply, esize_or_fml, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      omega)).comp ((PolyTimeFun.id (List Fml)).pair (const (Fml.const false))))
    Fml.orList fun _ => rfl

@[simp] theorem orListP_apply (l : List Fml) : orListP l = Fml.orList l := rfl

/-! ## Equality and comparison with a constant -/

/-- `Fml.eqStep`. -/
noncomputable def eqStepP : PolyTimeFun (Fml × (Fml × Bool)) Fml :=
  Fml.andF.comp (fst.pair (PolyTimeFun.ite (snd.comp snd) (fst.comp snd)
    (Fml.notF.comp (fst.comp snd))))

@[simp] theorem eqStepP_apply (p : Fml × (Fml × Bool)) : eqStepP p = Fml.eqStep p.1 p.2 := rfl

/-- The step of `eqConst` grows the accumulator by at most the size of the pair plus 20. -/
theorem eqStepP_bound (s : Fml) (a : Fml × Bool) :
    esize (eqStepP (s, a)) ≤ esize s + (X + C 20).eval (esize a) := by
  obtain ⟨f, bb⟩ := a
  simp only [eqStepP_apply, Fml.eqStep, esize_and_fml, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, esize_prod]
  have h1 : esize (if bb then f else Fml.not f) ≤ esize f + 12 := by
    split_ifs
    · omega
    · rw [esize_not_fml]
  omega

/-- `Fml.eqConst`. -/
noncomputable def eqConstP : PolyTimeFun (List Fml × BitStr) Fml :=
  congr ((foldlAdd eqStepP (X + C 20) eqStepP_bound).comp
      (zip.pair (const (Fml.const true))))
    (fun p => Fml.eqConst p.1 p.2) fun _ => rfl

@[simp] theorem eqConstP_apply (p : List Fml × BitStr) : eqConstP p = Fml.eqConst p.1 p.2 := rfl

/-! ## Sizes of the derived builders -/

theorem esize_constFml_le (b : Bool) : esize (Fml.const b) ≤ 9 := by cases b <;> decide

theorem esize_xnor_fml (f g : Fml) : esize (Fml.xnor f g) = 2 * esize f + 2 * esize g + 47 := by
  simp only [Fml.xnor, esize_or_fml, esize_and_fml, esize_not_fml]
  omega

/-! ## The derived combinators -/

/-- `Fml.xnor`. -/
noncomputable def xnorP : PolyTimeFun (Fml × Fml) Fml :=
  Fml.orF.comp (Fml.andF.pair (Fml.andF.comp ((Fml.notF.comp fst).pair (Fml.notF.comp snd))))

@[simp] theorem xnorP_apply (p : Fml × Fml) : xnorP p = Fml.xnor p.1 p.2 := rfl

/-- `Fml.xor`. -/
noncomputable def xorP : PolyTimeFun (Fml × Fml) Fml :=
  Fml.orF.comp ((Fml.andF.comp (fst.pair (Fml.notF.comp snd))).pair
    (Fml.andF.comp ((Fml.notF.comp fst).pair snd)))

@[simp] theorem xorP_apply (p : Fml × Fml) : xorP p = Fml.xor p.1 p.2 := rfl

/-- `Fml.mux`. -/
noncomputable def muxP : PolyTimeFun (Fml × Fml × Fml) Fml :=
  Fml.orF.comp ((Fml.andF.comp (fst.pair (fst.comp snd))).pair
    (Fml.andF.comp ((Fml.notF.comp fst).pair (snd.comp snd))))

@[simp] theorem muxP_apply (p : Fml × Fml × Fml) : muxP p = Fml.mux p.1 p.2.1 p.2.2 := rfl

/-- `Fml.sum3`. -/
noncomputable def sum3P : PolyTimeFun (Fml × Fml × Fml) Fml :=
  xorP.comp ((xorP.comp (fst.pair (fst.comp snd))).pair (snd.comp snd))

@[simp] theorem sum3P_apply (p : Fml × Fml × Fml) : sum3P p = Fml.sum3 p.1 p.2.1 p.2.2 := rfl

/-- `Fml.maj3`. -/
noncomputable def maj3P : PolyTimeFun (Fml × Fml × Fml) Fml :=
  Fml.orF.comp ((Fml.andF.comp (fst.pair (fst.comp snd))).pair
    (Fml.andF.comp ((Fml.orF.comp (fst.pair (fst.comp snd))).pair (snd.comp snd))))

@[simp] theorem maj3P_apply (p : Fml × Fml × Fml) : maj3P p = Fml.maj3 p.1 p.2.1 p.2.2 := rfl

/-! ## Comparison with a constant -/

/-- `Fml.ltStep`. -/
noncomputable def ltStepP : PolyTimeFun (Fml × (Fml × Bool)) Fml :=
  Fml.orF.comp
    ((Fml.andF.comp ((Fml.notF.comp (fst.comp snd)).pair (Fml.constF.comp (snd.comp snd)))).pair
      (Fml.andF.comp ((xnorP.comp ((fst.comp snd).pair (Fml.constF.comp (snd.comp snd)))).pair fst)))

@[simp] theorem ltStepP_apply (p : Fml × (Fml × Bool)) : ltStepP p = Fml.ltStep p.1 p.2 := rfl

theorem ltStepP_bound (s : Fml) (a : Fml × Bool) :
    esize (ltStepP (s, a)) ≤ esize s + (C 3 * X + C 200).eval (esize a) := by
  obtain ⟨f, bb⟩ := a
  have hc := esize_constFml_le bb
  simp only [ltStepP_apply, Fml.ltStep, esize_or_fml, esize_and_fml, esize_not_fml,
    esize_xnor_fml, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, esize_prod]
  omega

/-- `Fml.ltConst`. -/
noncomputable def ltConstP : PolyTimeFun (List Fml × BitStr) Fml :=
  congr ((foldlAdd ltStepP (C 3 * X + C 200) ltStepP_bound).comp
      (zip.pair (const (Fml.const false))))
    (fun p => Fml.ltConst p.1 p.2) fun _ => rfl

@[simp] theorem ltConstP_apply (p : List Fml × BitStr) : ltConstP p = Fml.ltConst p.1 p.2 := rfl

/-! ## Comparison of two fields -/

/-- `Fml.eqFStep`. -/
noncomputable def eqFStepP : PolyTimeFun (Fml × (Fml × Fml)) Fml :=
  Fml.andF.comp (fst.pair (xnorP.comp snd))

@[simp] theorem eqFStepP_apply (p : Fml × (Fml × Fml)) : eqFStepP p = Fml.eqFStep p.1 p.2 := rfl

theorem eqFStepP_bound (s : Fml) (a : Fml × Fml) :
    esize (eqFStepP (s, a)) ≤ esize s + (C 2 * X + C 60).eval (esize a) := by
  obtain ⟨f, g⟩ := a
  simp only [eqFStepP_apply, Fml.eqFStep, esize_and_fml, esize_xnor_fml, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, esize_prod]
  omega

/-- `Fml.eqFields`. -/
noncomputable def eqFieldsP : PolyTimeFun (List Fml × List Fml) Fml :=
  congr ((foldlAdd eqFStepP (C 2 * X + C 60) eqFStepP_bound).comp
      (zip.pair (const (Fml.const true))))
    (fun p => Fml.eqFields p.1 p.2) fun _ => rfl

@[simp] theorem eqFieldsP_apply (p : List Fml × List Fml) : eqFieldsP p = Fml.eqFields p.1 p.2 := rfl

/-- `Fml.ltFStep`. -/
noncomputable def ltFStepP : PolyTimeFun (Fml × (Fml × Fml)) Fml :=
  Fml.orF.comp ((Fml.andF.comp ((Fml.notF.comp (fst.comp snd)).pair (snd.comp snd))).pair
    (Fml.andF.comp ((xnorP.comp snd).pair fst)))

@[simp] theorem ltFStepP_apply (p : Fml × (Fml × Fml)) : ltFStepP p = Fml.ltFStep p.1 p.2 := rfl

theorem ltFStepP_bound (s : Fml) (a : Fml × Fml) :
    esize (ltFStepP (s, a)) ≤ esize s + (C 4 * X + C 100).eval (esize a) := by
  obtain ⟨f, g⟩ := a
  simp only [ltFStepP_apply, Fml.ltFStep, esize_or_fml, esize_and_fml, esize_not_fml,
    esize_xnor_fml, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, esize_prod]
  omega

/-- `Fml.ltFields`. -/
noncomputable def ltFieldsP : PolyTimeFun (List Fml × List Fml) Fml :=
  congr ((foldlAdd ltFStepP (C 4 * X + C 100) ltFStepP_bound).comp
      (zip.pair (const (Fml.const false))))
    (fun p => Fml.ltFields p.1 p.2) fun _ => rfl

@[simp] theorem ltFieldsP_apply (p : List Fml × List Fml) :
    ltFieldsP p = Fml.ltFields p.1 p.2 := rfl

/-! ## Constant and input vectors -/

/-- `Fml.constBits`. -/
noncomputable def constBitsP : PolyTimeFun BitStr (List Fml) :=
  congr (map Fml.constF) Fml.constBits fun _ => rfl

@[simp] theorem constBitsP_apply (c : BitStr) : constBitsP c = Fml.constBits c := rfl

/-! ## The vector of input formulas -/

theorem esize_list_le_of_forall {α : Type*} [SizedEncoding α] (k : ℕ) : ∀ l : List α,
    (∀ a ∈ l, esize a ≤ k) → esize l ≤ l.length * (k + 1) + 1
  | [], _ => by simp
  | a :: l, h => by
    rw [esize_list_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := esize_list_le_of_forall k l fun x hx => h x (List.mem_cons_of_mem _ hx)
    have h3 : (l.length + 1) * (k + 1) = l.length * (k + 1) + (k + 1) := by ring
    omega

theorem esize_mem_range'_le {a n x : ℕ} (h : x ∈ List.range' a n) : esize x ≤ 4 * esize (a + n) + 1 := by
  rw [List.mem_range'] at h
  obtain ⟨i, hi, rfl⟩ := h
  have h1 := esize_nat_le (a + 1 * i)
  have h2 : Nat.size (a + 1 * i) ≤ Nat.size (a + n) := Nat.size_le_size (by omega)
  have h3 := size_le_esize_nat (a + n)
  omega

/-- The step building a range of indices, from the top down. -/
def rangeStep (st : ℕ × List ℕ) (_ : Unit) : ℕ × List ℕ := (st.1 + 1, st.1 :: st.2)

theorem foldl_rangeStep : ∀ (u : Unary) (a : ℕ) (acc : List ℕ),
    u.foldl rangeStep (a, acc) = (a + u.length, (List.range' a u.length).reverse ++ acc)
  | [], a, acc => by simp
  | () :: u, a, acc => by
    show u.foldl rangeStep (a + 1, a :: acc) = _
    rw [foldl_rangeStep u]
    have h1 : List.range' a (u.length + 1) = a :: List.range' (a + 1) u.length := List.range'_succ ..
    simp only [List.length_cons, h1, List.reverse_cons, List.append_assoc, List.singleton_append,
      Prod.mk.injEq]
    exact ⟨by omega, trivial⟩

/-- The step of the range, as a program. -/
noncomputable def rangeStepF : PolyTimeFun ((ℕ × List ℕ) × Unit) (ℕ × List ℕ) :=
  (inc.comp (fst.comp fst)).pair (cons (fst.comp fst) (snd.comp fst))

@[simp] theorem rangeStepF_apply (p : (ℕ × List ℕ) × Unit) : rangeStepF p = rangeStep p.1 p.2 := rfl

theorem rangeStepF_bounded : FoldBounded rangeStepF (C 30 * (X + 1) * (X + 1)) := by
  intro l s₀ pre xs hl
  obtain ⟨a, acc⟩ := s₀
  set N := esize (l, ((a, acc) : ℕ × List ℕ)) with hN
  have hNe : N = esize l + (esize a + esize acc + 1) + 1 := by simp [hN]
  have hpre : pre.length ≤ esize l := by
    have := congrArg List.length hl
    have := length_le_esize_list l
    simp only [List.length_append] at *; omega
  show esize (List.foldl (fun s b => rangeStepF (s, b)) (a, acc) pre) ≤ _
  rw [show (fun (s : ℕ × List ℕ) (b : Unit) => rangeStepF (s, b)) = rangeStep from rfl,
    foldl_rangeStep pre a acc]
  have h1 : esize (a + pre.length) ≤ 5 * N := by
    have := esize_nat_add_le a pre.length
    omega
  have h2 : ∀ x ∈ List.range' a pre.length, esize x ≤ 20 * N + 1 := by
    intro x hx
    have := esize_mem_range'_le hx
    omega
  have h3 := esize_list_le_of_forall (20 * N + 1) (List.range' a pre.length) h2
  rw [List.length_range'] at h3
  have h4 : pre.length * (20 * N + 1 + 1) ≤ N * (20 * N + 2) := by
    exact Nat.mul_le_mul (by omega) (by omega)
  have h5 : N * (20 * N + 2) = 20 * (N * N) + 2 * N := by ring
  have h6 := esize_list_append (List.range' a pre.length).reverse acc
  rw [esize_list_reverse] at h6
  have h7 : esize ((a + pre.length, (List.range' a pre.length).reverse ++ acc) :
      ℕ × List ℕ) = esize (a + pre.length) +
      esize ((List.range' a pre.length).reverse ++ acc) + 1 := rfl
  have hexp : (C 30 * (X + 1) * (X + 1)).eval N = 30 * (N * N) + 60 * N + 30 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  rw [hexp]
  omega

/-- `List.range'`, the length in unary. -/
noncomputable def range'P : PolyTimeFun (ℕ × Unary) (List ℕ) :=
  congr (reverse.comp (snd.comp
      ((foldl rangeStepF (C 30 * (X + 1) * (X + 1)) rangeStepF_bounded).comp
        (snd.pair (fst.pair (const []))))))
    (fun p => List.range' p.1 p.2.length) (by
      rintro ⟨a, u⟩
      simp only [comp_apply, reverse_apply, snd_apply, foldl_apply, pair_apply,
        fst_apply, const_apply, rangeStepF_apply]
      rw [foldl_rangeStep u a []]
      simp only [List.append_nil, List.reverse_reverse])

@[simp] theorem range'P_apply (p : ℕ × Unary) : range'P p = List.range' p.1 p.2.length := rfl

/-- `Fml.field`, the width in unary. -/
noncomputable def fieldP : PolyTimeFun (ℕ × Unary) (List Fml) :=
  congr ((map Fml.inpF).comp range'P) (fun p => Fml.field p.1 p.2.length) (by
    rintro ⟨a, u⟩
    simp only [comp_apply, map_apply, range'P_apply]
    rfl)

@[simp] theorem fieldP_apply (p : ℕ × Unary) : fieldP p = Fml.field p.1 p.2.length := rfl

/-! ## The adder -/

theorem esize_xor_fml (f g : Fml) : esize (Fml.xor f g) = 2 * esize f + 2 * esize g + 47 := by
  simp only [Fml.xor, esize_or_fml, esize_and_fml, esize_not_fml]
  omega

theorem esize_maj3_fml (f g h : Fml) :
    esize (Fml.maj3 f g h) = 2 * esize f + 2 * esize g + esize h + 32 := by
  simp only [Fml.maj3, esize_or_fml, esize_and_fml]
  omega

theorem esize_sum3_fml (f g h : Fml) :
    esize (Fml.sum3 f g h) = 4 * esize f + 4 * esize g + 2 * esize h + 141 := by
  simp only [Fml.sum3, esize_xor_fml]
  omega

/-- The carry out of the adder grows linearly in the width. -/
theorem addBits_carry_le (E : ℕ) : ∀ (fs : List Fml) (c : BitStr) (cin : Fml),
    (∀ f ∈ fs, esize f ≤ E) →
      esize (Fml.addBits fs c cin).2 ≤ esize cin + fs.length * (2 * E + 50)
  | [], c, cin, _ => by simp [Fml.addBits]
  | f :: fs, [], cin, _ => by
    simp only [Fml.addBits, List.length_cons]
    have : (fs.length + 1) * (2 * E + 50) = fs.length * (2 * E + 50) + (2 * E + 50) := by ring
    omega
  | f :: fs, b :: c, cin, h => by
    have hf : esize f ≤ E := h f (List.mem_cons_self ..)
    have hcb := esize_constFml_le b
    have hstep : esize (Fml.maj3 f (Fml.const b) cin) ≤ esize cin + (2 * E + 50) := by
      rw [esize_maj3_fml]; omega
    have hIH := addBits_carry_le E fs c (Fml.maj3 f (Fml.const b) cin)
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hlen : (fs.length + 1) * (2 * E + 50) = fs.length * (2 * E + 50) + (2 * E + 50) := by ring
    show esize (Fml.addBits fs c (Fml.maj3 f (Fml.const b) cin)).2 ≤ _
    rw [List.length_cons]
    omega

/-- Every sum bit of the adder is bounded by the carry bound. -/
theorem addBits_mem_le (E : ℕ) : ∀ (fs : List Fml) (c : BitStr) (cin : Fml),
    (∀ f ∈ fs, esize f ≤ E) → ∀ s ∈ (Fml.addBits fs c cin).1,
      esize s ≤ 4 * E + 2 * (esize cin + fs.length * (2 * E + 50)) + 200
  | [], c, cin, _ => by simp [Fml.addBits]
  | f :: fs, [], cin, _ => by simp [Fml.addBits]
  | f :: fs, b :: c, cin, h => by
    have hf : esize f ≤ E := h f (List.mem_cons_self ..)
    have hcb := esize_constFml_le b
    have hstep : esize (Fml.maj3 f (Fml.const b) cin) ≤ esize cin + (2 * E + 50) := by
      rw [esize_maj3_fml]; omega
    have hIH := addBits_mem_le E fs c (Fml.maj3 f (Fml.const b) cin)
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hlen : (fs.length + 1) * (2 * E + 50) = fs.length * (2 * E + 50) + (2 * E + 50) := by ring
    intro s hs
    rw [List.length_cons]
    show esize s ≤ 4 * E + 2 * (esize cin + (fs.length + 1) * (2 * E + 50)) + 200
    have hmem : s = Fml.sum3 f (Fml.const b) cin ∨
        s ∈ (Fml.addBits fs c (Fml.maj3 f (Fml.const b) cin)).1 := by
      have : (Fml.addBits (f :: fs) (b :: c) cin).1 = Fml.sum3 f (Fml.const b) cin ::
          (Fml.addBits fs c (Fml.maj3 f (Fml.const b) cin)).1 := rfl
      rw [this, List.mem_cons] at hs
      exact hs
    rcases hmem with rfl | hs'
    · rw [esize_sum3_fml]; omega
    · have := hIH s hs'
      omega

/-- The step of the adder: the carry and the reversed sum bits. -/
def addStep (st : Fml × List Fml) (p : Fml × Bool) : Fml × List Fml :=
  (Fml.maj3 p.1 (Fml.const p.2) st.1, Fml.sum3 p.1 (Fml.const p.2) st.1 :: st.2)

theorem foldl_addStep : ∀ (fs : List Fml) (c : BitStr) (cin : Fml) (acc : List Fml),
    (fs.zip c).foldl addStep (cin, acc) =
      ((Fml.addBits fs c cin).2, (Fml.addBits fs c cin).1.reverse ++ acc)
  | [], c, cin, acc => by simp [Fml.addBits]
  | f :: fs, [], cin, acc => by simp [Fml.addBits]
  | f :: fs, b :: c, cin, acc => by
    rw [List.zip_cons_cons, List.foldl_cons]
    show (fs.zip c).foldl addStep (Fml.maj3 f (Fml.const b) cin,
      Fml.sum3 f (Fml.const b) cin :: acc) = _
    rw [foldl_addStep fs c (Fml.maj3 f (Fml.const b) cin)]
    show _ = ((Fml.addBits fs c (Fml.maj3 f (Fml.const b) cin)).2,
      (Fml.sum3 f (Fml.const b) cin :: (Fml.addBits fs c (Fml.maj3 f (Fml.const b) cin)).1).reverse
        ++ acc)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/-- The step of the adder, as a program. -/
noncomputable def addStepF : PolyTimeFun ((Fml × List Fml) × (Fml × Bool)) (Fml × List Fml) :=
  (maj3P.comp ((fst.comp snd).pair ((Fml.constF.comp (snd.comp snd)).pair (fst.comp fst)))).pair
    (cons (sum3P.comp ((fst.comp snd).pair ((Fml.constF.comp (snd.comp snd)).pair (fst.comp fst))))
      (snd.comp fst))

@[simp] theorem addStepF_apply (p : (Fml × List Fml) × (Fml × Bool)) :
    addStepF p = addStep p.1 p.2 := rfl

theorem zip_map_fst_snd {α β : Type*} : ∀ l : List (α × β),
    (l.map Prod.fst).zip (l.map Prod.snd) = l
  | [] => rfl
  | q :: l => by rw [List.map_cons, List.map_cons, List.zip_cons_cons, zip_map_fst_snd l]

theorem length_addBits_le : ∀ (fs : List Fml) (c : BitStr) (cin : Fml),
    (Fml.addBits fs c cin).1.length ≤ fs.length
  | [], _, _ => by simp [Fml.addBits]
  | f :: fs, [], _ => by simp [Fml.addBits]
  | f :: fs, b :: c, cin => by
    show (Fml.sum3 f (Fml.const b) cin ::
      (Fml.addBits fs c (Fml.maj3 f (Fml.const b) cin)).1).length ≤ (f :: fs).length
    rw [List.length_cons, List.length_cons]
    have := length_addBits_le fs c (Fml.maj3 f (Fml.const b) cin)
    omega

theorem addStepF_bounded : FoldBounded addStepF (C 400 * (X + 1) * (X + 1) * (X + 1)) := by
  intro l s₀ pre xs hl
  obtain ⟨cin, acc⟩ := s₀
  set N := esize (l, ((cin, acc) : Fml × List Fml)) with hN
  have hNe : N = esize l + (esize cin + esize acc + 1) + 1 := by simp [hN]
  clear_value N
  have hpre : pre.length ≤ esize l := by
    have := congrArg List.length hl
    have := length_le_esize_list l
    simp only [List.length_append] at *; omega
  have hE : ∀ q ∈ pre, esize q.1 ≤ N := by
    intro q hq
    have h1 := esize_mem_le (show q ∈ l by rw [hl]; exact List.mem_append_left _ hq)
    have h2 : esize q.1 + esize q.2 + 1 = esize q := by
      obtain ⟨u, v⟩ := q; rfl
    omega
  show esize (List.foldl (fun s b => addStepF (s, b)) (cin, acc) pre) ≤ _
  rw [show (fun (s : Fml × List Fml) (b : Fml × Bool) => addStepF (s, b)) = addStep from rfl,
    ← zip_map_fst_snd pre, foldl_addStep (pre.map Prod.fst) (pre.map Prod.snd) cin acc]
  have hfsE : ∀ f ∈ pre.map Prod.fst, esize f ≤ N := by
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨q, hq, rfl⟩ := hf
    exact hE q hq
  have hcar := addBits_carry_le N (pre.map Prod.fst) (pre.map Prod.snd) cin hfsE
  have hmem := addBits_mem_le N (pre.map Prod.fst) (pre.map Prod.snd) cin hfsE
  rw [List.length_map] at hcar hmem
  have hprodN : pre.length * (2 * N + 50) ≤ N * (2 * N + 50) := Nat.mul_le_mul (by omega) le_rfl
  have hcar' : esize (Fml.addBits (pre.map Prod.fst) (pre.map Prod.snd) cin).2 ≤
      N + N * (2 * N + 50) := by omega
  have hmem' : ∀ s ∈ (Fml.addBits (pre.map Prod.fst) (pre.map Prod.snd) cin).1,
      esize s ≤ 4 * N + 2 * (N + N * (2 * N + 50)) + 200 := by
    intro s hs
    have := hmem s hs
    omega
  have hlist := esize_list_le_of_forall (4 * N + 2 * (N + N * (2 * N + 50)) + 200)
    (Fml.addBits (pre.map Prod.fst) (pre.map Prod.snd) cin).1 hmem'
  have hlen1 : (Fml.addBits (pre.map Prod.fst) (pre.map Prod.snd) cin).1.length ≤ N := by
    have := length_addBits_le (pre.map Prod.fst) (pre.map Prod.snd) cin
    rw [List.length_map] at this
    omega
  have hprod2 : (Fml.addBits (pre.map Prod.fst) (pre.map Prod.snd) cin).1.length *
      (4 * N + 2 * (N + N * (2 * N + 50)) + 200 + 1) ≤
      N * (4 * N + 2 * (N + N * (2 * N + 50)) + 200 + 1) := Nat.mul_le_mul hlen1 le_rfl
  have happ := esize_list_append
    (Fml.addBits (pre.map Prod.fst) (pre.map Prod.snd) cin).1.reverse acc
  rw [esize_list_reverse] at happ
  obtain ⟨P, hP⟩ : ∃ P, P = N * N := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N * N * N := ⟨_, rfl⟩
  have hexp : (C 400 * (X + 1) * (X + 1) * (X + 1)).eval N =
      400 * Q + 1200 * P + 1200 * N + 400 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C]
    rw [hP, hQ]; ring
  have hNpos : 0 < N := by omega
  have hNN : P ≤ Q := by
    rw [hP, hQ]
    calc N * N = N * N * 1 := by ring
      _ ≤ N * N * N := Nat.mul_le_mul_left _ hNpos
  have hN1 : N ≤ P := by
    rw [hP]
    calc N = N * 1 := by ring
      _ ≤ N * N := Nat.mul_le_mul_left _ hNpos
  have he1 : N * (2 * N + 50) = 2 * P + 50 * N := by rw [hP]; ring
  have he2 : N * (4 * N + 2 * (N + N * (2 * N + 50)) + 200 + 1) =
      106 * P + 4 * Q + 201 * N := by rw [hP, hQ]; ring
  clear hP hQ
  rw [hexp, esize_prod]
  omega

/-- `Fml.addBits`. -/
noncomputable def addBitsP : PolyTimeFun ((List Fml × BitStr) × Fml) (List Fml × Fml) :=
  let F : PolyTimeFun ((List Fml × BitStr) × Fml) (Fml × List Fml) :=
    (foldl addStepF (C 400 * (X + 1) * (X + 1) * (X + 1)) addStepF_bounded).comp
      ((zip.comp fst).pair (snd.pair (const [])))
  congr ((reverse.comp (snd.comp F)).pair (fst.comp F))
    (fun p => Fml.addBits p.1.1 p.1.2 p.2) (by
      intro p
      show ((((zip p.1).foldl (fun s b => addStepF (s, b)) (p.2, [])).2).reverse,
        (((zip p.1).foldl (fun s b => addStepF (s, b)) (p.2, [])).1)) = _
      rw [show (fun (s : Fml × List Fml) (b : Fml × Bool) => addStepF (s, b)) = addStep from rfl,
        zip_apply, foldl_addStep]
      simp only [List.append_nil, List.reverse_reverse])

@[simp] theorem addBitsP_apply (p : (List Fml × BitStr) × Fml) :
    addBitsP p = Fml.addBits p.1.1 p.1.2 p.2 := rfl

/-- `Fml.addConstBits`. -/
noncomputable def addConstBitsP : PolyTimeFun (List Fml × BitStr) (List Fml) :=
  fst.comp (addBitsP.comp ((PolyTimeFun.id _).pair (const (Fml.const false))))

@[simp] theorem addConstBitsP_apply (p : List Fml × BitStr) :
    addConstBitsP p = Fml.addConstBits p.1 p.2 := rfl

/-- `Fml.addConstCarry`. -/
noncomputable def addConstCarryP : PolyTimeFun (List Fml × BitStr) Fml :=
  snd.comp (addBitsP.comp ((PolyTimeFun.id _).pair (const (Fml.const false))))

@[simp] theorem addConstCarryP_apply (p : List Fml × BitStr) :
    addConstCarryP p = Fml.addConstCarry p.1 p.2 := rfl

/-- `Fml.addConstRel`. -/
noncomputable def addConstRelP : PolyTimeFun ((List Fml × List Fml) × BitStr) Fml :=
  Fml.andF.comp
    ((eqFieldsP.comp ((snd.comp fst).pair (addConstBitsP.comp ((fst.comp fst).pair snd)))).pair
      (Fml.notF.comp (addConstCarryP.comp ((fst.comp fst).pair snd))))

@[simp] theorem addConstRelP_apply (p : (List Fml × List Fml) × BitStr) :
    addConstRelP p = Fml.addConstRel p.1.1 p.1.2 p.2 := rfl

/-! ## Padding -/

/-- `padBits`, the width in unary. -/
noncomputable def padP : PolyTimeFun (Unary × BitStr) BitStr :=
  congr (ap₂ append snd (ap₂ replicate (ap₂ drop fst (ap₁ length snd)) (const false)))
    (fun p => padBits p.1.length p.2) (by
      rintro ⟨u, l⟩
      simp only [ap₂_apply, ap₁_apply, append_apply, replicate_apply, drop_apply, snd_apply,
        fst_apply, length_apply, length_unary, List.length_drop, padBits, const_apply])

@[simp] theorem padP_apply (p : Unary × BitStr) : padP p = padBits p.1.length p.2 := rfl

/-! ## The two's complement -/

/-- The successor on bit strings. -/
noncomputable def incBitsP : PolyTimeFun BitStr BitStr where
  toFun := incBits
  code := Prog.incBitsProg
  closed := Prog.incBitsProg_wellScoped
  timeBound := (X + 2) * (3 * X + 32)
  computes l := by
    obtain ⟨t, ht, hrun⟩ := Prog.incBitsProg_runs l
    refine ⟨t, ?_, hrun⟩
    refine ht.trans ?_
    have h1 : l.length ≤ esize l := length_le_esize_bitStr _
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact Nat.mul_le_mul (by omega) le_rfl

@[simp] theorem incBitsP_apply (l : BitStr) : incBitsP l = incBits l := rfl

/-- Negation on booleans. -/
noncomputable def notBoolP : PolyTimeFun Bool Bool :=
  congr (PolyTimeFun.ite (PolyTimeFun.id Bool) (const false) (const true)) Bool.not (by
    intro b
    cases b <;> rfl)

@[simp] theorem notBoolP_apply (b : Bool) : notBoolP b = !b := rfl

/-- `twosComp`. -/
noncomputable def twosCompP : PolyTimeFun BitStr BitStr :=
  congr (take.comp ((incBitsP.comp (map notBoolP)).pair length)) twosComp (by
    intro c
    simp only [comp_apply, take_apply, pair_apply, incBitsP_apply, map_apply, length_apply,
      length_unary]
    rfl)

@[simp] theorem twosCompP_apply (c : BitStr) : twosCompP c = twosComp c := rfl

/-- `Fml.subConstBits`. -/
noncomputable def subConstBitsP : PolyTimeFun (List Fml × BitStr) (List Fml) :=
  congr (addConstBitsP.comp (fst.pair (twosCompP.comp snd)))
    (fun p => Fml.subConstBits p.1 p.2) fun _ => rfl

@[simp] theorem subConstBitsP_apply (p : List Fml × BitStr) :
    subConstBitsP p = Fml.subConstBits p.1 p.2 := rfl

end MIPRE.SAT

end

/- MIPRE.Foundations.SAT.ArrayProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-!
# Equality and binary-indexed array access as ambient programs

Formula variables and circuit wires are binary indices. Looking them up must not
first expand the index to unary: a malformed index can be exponentially larger
than its encoding. The programs here scan the supplied array and compare binary
indices, so their bounds apply to malformed inputs as well.
-/

namespace MIPRE.SAT.ArrayProg

open Cost Cost.PolyTimeFun Polynomial

def eqStep (s : BitStr × Bool) (b : Bool) : BitStr × Bool :=
  match s.1 with
  | [] => ([], false)
  | a :: as => (as, s.2 && (a == b))

def finishEq (s : BitStr × Bool) : Bool := s.2 && s.1.isEmpty

theorem esize_bool_le (b : Bool) : esize b ≤ 3 := by cases b <;> decide

theorem fold_eqStep (a b : BitStr) (ok : Bool) :
    finishEq (b.foldl eqStep (a, ok)) = (ok && decide (a = b)) := by
  induction b generalizing a ok with
  | nil => cases a <;> simp [finishEq]
  | cons b bs ih =>
    cases a with
    | nil => simp [List.foldl_cons, eqStep, ih]
    | cons a as =>
      rw [List.foldl_cons]
      simp only [eqStep, ih, List.cons.injEq]
      cases a <;> cases b <;> cases ok <;> simp

noncomputable def eqStepP : PolyTimeFun ((BitStr × Bool) × Bool) (BitStr × Bool) :=
  congr ((casesList (const ([], false))
    ((snd.comp snd).pair
      (ite (fst.comp fst)
        (ite (fst.comp snd) (snd.comp fst)
          (ite (snd.comp fst) (const false) (const true))) (const false)))).comp
      (((snd.comp fst).pair snd).pair (fst.comp fst)))
    (fun p => eqStep p.1 p.2) (by
      rintro ⟨⟨l, ok⟩, b⟩
      cases l with
      | nil => rfl
      | cons a as => cases ok <;> cases a <;> cases b <;> rfl)

theorem fold_eqStep_size (bs a : BitStr) (ok : Bool) :
    esize (bs.foldl eqStep (a, ok)) ≤ esize a + 4 := by
  induction bs generalizing a ok with
  | nil =>
    have h := esize_bool_le ok
    simp only [List.foldl_nil, esize_prod]
    omega
  | cons b bs ih =>
    cases a with
    | nil => exact ih [] false
    | cons a as =>
      have h := ih as (ok && (a == b))
      simpa only [List.foldl_cons, eqStep] using
        h.trans (by simp only [esize_list_cons]; omega)

/-- Exact equality of bit strings, including their lengths. -/
noncomputable def eqBits : PolyTimeFun (BitStr × BitStr) Bool :=
  let step := foldl eqStepP (X + C 4) (by
    rintro l ⟨a, ok⟩ pre post h
    have hb := fold_eqStep_size pre a ok
    change esize (pre.foldl eqStep (a, ok)) ≤ _
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod]
    omega)
  let empty : PolyTimeFun BitStr Bool :=
    (casesList (const true) (const false)).comp ((const ()).pair (PolyTimeFun.id _))
  congr ((ite snd (empty.comp fst) (const false)).comp
    (step.comp (snd.pair (fst.pair (const true)))))
    (fun p => decide (p.1 = p.2)) (by
      rintro ⟨a, b⟩
      change (if (b.foldl eqStep (a, true)).2 then
        empty (b.foldl eqStep (a, true)).1 else false) = _
      have he : ∀ l, empty l = l.isEmpty := by intro l; cases l <;> rfl
      rw [he]
      have hh := fold_eqStep a b true
      cases hs : (b.foldl eqStep (a, true)).2 <;> simpa [finishEq, hs] using hh)

@[simp] theorem eqBits_apply (p : BitStr × BitStr) : eqBits p = decide (p.1 = p.2) := rfl

/-- Equality of binary natural numbers, without unary expansion. -/
noncomputable def eqNat : PolyTimeFun (ℕ × ℕ) Bool :=
  let bits : PolyTimeFun ℕ BitStr := ofEncodeEq Nat.bits (fun _ => rfl)
  congr (ap₂ eqBits (bits.comp fst) (bits.comp snd))
    (fun p => decide (p.1 = p.2)) (by
      intro p
      change decide (p.1.bits = p.2.bits) = decide (p.1 = p.2)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h => by simpa only [bitsVal_bits] using congrArg bitsVal h,
        fun h => congrArg Nat.bits h⟩)

@[simp] theorem eqNat_apply (p : ℕ × ℕ) : eqNat p = decide (p.1 = p.2) := rfl

section Lookup

variable {α : Type*} [SizedEncoding α]

def lookupStep (s : ℕ × α) (a : ℕ × α) : ℕ × α :=
  (s.1, if a.1 = s.1 then a.2 else s.2)

noncomputable def lookupStepP : PolyTimeFun ((ℕ × α) × (ℕ × α)) (ℕ × α) :=
  congr ((fst.comp fst).pair (ite (ap₂ eqNat (fst.comp snd) (fst.comp fst))
    (snd.comp snd) (snd.comp fst))) (fun p => lookupStep p.1 p.2) (by
      intro p
      simp only [pair_apply, comp_apply, fst_apply, PolyTimeFun.ite_apply, ap₂_apply, eqNat_apply,
        snd_apply, decide_eq_true_eq, lookupStep])

omit [SizedEncoding α] in
theorem fold_lookupStep (l : List (ℕ × α)) (k : ℕ) (d : α) :
    l.reverse.foldl lookupStep (k, d) =
      (k, l.foldr (fun a acc => if a.1 = k then a.2 else acc) d) := by
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    rfl

omit [SizedEncoding α] in
theorem indexed_lookup (l : List α) (base t : ℕ) (d : α) :
    ((List.range' base l.length).zip l).foldr
      (fun a acc => if a.1 = base + t then a.2 else acc) d = l.getD t d := by
  induction l generalizing base t with
  | nil => simp
  | cons a l ih =>
    cases t with
    | zero => simp [List.range'_succ]
    | succ t =>
      simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldr_cons]
      rw [if_neg (by omega)]
      have he : base + (t + 1) = (base + 1) + t := by omega
      simpa only [he, List.getD_cons_succ] using ih (base + 1) t

/-- Read a binary-indexed array, returning the fixed default outside its bounds.
The scan is bounded by the array length, independently of the magnitude of the index. -/
noncomputable def getD (d : α) : PolyTimeFun (ℕ × List α) α :=
  let indexed : PolyTimeFun (List α) (List (ℕ × α)) :=
    ap₂ zip (ap₂ range'P (const 0) length) (PolyTimeFun.id _)
  let scan := foldlAdd lookupStepP X (by
    rintro ⟨k, v⟩ ⟨j, a⟩
    change esize (lookupStep (k, v) (j, a)) ≤ _
    simp only [lookupStep, esize_prod, Polynomial.eval_X]
    split_ifs <;> omega)
  congr (snd.comp (scan.comp ((PolyTimeFun.reverse.comp (indexed.comp snd)).pair
    (fst.pair (const d))))) (fun p => p.2.getD p.1 d) (by
      rintro ⟨k, l⟩
      simp only [comp_apply, snd_apply, pair_apply, fst_apply, reverse_apply, scan,
        foldlAdd_apply, indexed, ap₂_apply, range'P_apply, length_apply, length_unary,
        zip_apply, id_apply, const_apply]
      change (((List.range' 0 l.length).zip l).reverse.foldl lookupStep (k, d)).2 = _
      rw [fold_lookupStep]
      simpa only [Nat.zero_add] using indexed_lookup l 0 k d)

@[simp] theorem getD_apply (d : α) (p : ℕ × List α) : getD d p = p.2.getD p.1 d := rfl

end Lookup

end MIPRE.SAT.ArrayProg

end


