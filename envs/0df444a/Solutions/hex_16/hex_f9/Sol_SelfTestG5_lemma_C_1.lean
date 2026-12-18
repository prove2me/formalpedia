-- Prove2me | solution 1 for SelfTestG5.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:15:36.238947+00:00
-- url     : https://prove2.me/submissions/ad0589f0-6fb7-4c7d-932c-6481c8e69da8

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit
import Definitions.hex_46.hex_47.Def_SelfTestG5_Support

open Matrix
open scoped Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace W59C2

open SelfTestG5

section Ops

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem aliceOp_apply (X : Matrix ιA ιA ℂ) (v : (ιA × ιB) × ιE → ℂ) (p : ιA) (q : ιB) (e : ιE) :
    ((aliceOp X : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) *ᵥ v) ((p, q), e) =
      ∑ p', X p p' * v ((p', q), e) := by
  simp only [aliceOp, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem bobOp_apply (Y : Matrix ιB ιB ℂ) (v : (ιA × ιB) × ιE → ℂ) (p : ιA) (q : ιB) (e : ιE) :
    ((bobOp Y : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) *ᵥ v) ((p, q), e) =
      ∑ q', Y q q' * v ((p, q'), e) := by
  simp only [bobOp, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, one_mul]

theorem aliceOp_mul (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X * X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) =
      aliceOp X * aliceOp X' := by
  unfold aliceOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]

theorem bobOp_mul (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y * Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y * bobOp Y' := by
  unfold bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, one_mul]

theorem aliceOp_bobOp (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (aliceOp X : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) * bobOp Y = jointOp X Y := by
  unfold aliceOp bobOp jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul]

theorem bobOp_aliceOp (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (bobOp Y : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) * aliceOp X = jointOp X Y := by
  unfold aliceOp bobOp jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, one_mul]

theorem aliceOp_add (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X + X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = aliceOp X + aliceOp X' := by
  unfold aliceOp; rw [add_kronecker, add_kronecker]

theorem bobOp_add (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y + Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y + bobOp Y' := by
  unfold bobOp; rw [kronecker_add, add_kronecker]

theorem aliceOp_one :
    (aliceOp (1 : Matrix ιA ιA ℂ) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = 1 := by
  unfold aliceOp; rw [one_kronecker_one, one_kronecker_one]

theorem bobOp_one :
    (bobOp (1 : Matrix ιB ιB ℂ) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = 1 := by
  unfold bobOp; rw [one_kronecker_one, one_kronecker_one]

theorem aliceOp_sub (X X' : Matrix ιA ιA ℂ) :
    (aliceOp (X - X') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = aliceOp X - aliceOp X' := by
  rw [eq_sub_iff_add_eq, ← aliceOp_add, sub_add_cancel]

theorem bobOp_sub (Y Y' : Matrix ιB ιB ℂ) :
    (bobOp (Y - Y') : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ) = bobOp Y - bobOp Y' := by
  rw [eq_sub_iff_add_eq, ← bobOp_add, sub_add_cancel]

end Ops

/-- The transpose trick on `Σ_{i<4} |ii⟩η + ϕ`. -/
theorem transpose_trick {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ)
    (P : Matrix (Fin 5) (Fin 5) ℂ) (hP : Pᵀ = P) :
    (aliceOp (blockOf P) : Matrix _ _ ℂ) *ᵥ c3vec η ϕ = bobOp (blockOf P) *ᵥ c3vec η ϕ := by
  have hs : ∀ i j, P i j = P j i := fun i j => by
    have := congrFun (congrFun hP j) i; simpa [transpose_apply] using this
  funext ⟨⟨p, q⟩, e⟩
  rw [aliceOp_apply, bobOp_apply]
  rcases p with ⟨i, κ⟩ | l <;> rcases q with ⟨j, κ'⟩ | l'
  · simp only [blockOf, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, kroneckerMap_apply, submatrix_apply, one_apply, c3vec, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero, ite_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel]
    rw [hs]
  · simp [blockOf, Fintype.sum_sum_type, c3vec]
  · simp [blockOf, Fintype.sum_sum_type, c3vec]
  · simp [blockOf, Fintype.sum_sum_type, c3vec, one_apply]

/-! ### Integer data of the game (as in Corollary 2.5) -/

/-- Table 1 (unnormalized) with integer entries. -/
def aZ : Fin 4 → Fin 5 → Fin 5 → ℤ :=
  ![![![1, -1, 0, 0, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, -1, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 1], ![1, 0, -1, 0, 0], ![1, 0, 1, 0, 0], ![0, 1, 0, -1, 0], ![0, 1, 0, 1, 0]],
    ![![0, 1, -1, 0, 0], ![0, 1, 1, 0, 0], ![1, 0, 0, 0, -1], ![1, 0, 0, 0, 1], ![0, 0, 0, 1, 0]],
    ![![1, 0, 0, -1, 0], ![1, 0, 0, 1, 0], ![0, 0, 1, 0, -1], ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0]]]

/-- Table 2 (unnormalized), scaled by two, with integer entries. -/
def bZ : Fin 3 → Fin 5 → Fin 5 → ℤ :=
  ![![![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 2, 0], ![0, 0, 0, 0, 2]],
    ![![-1, -1, -1, 1, 0], ![1, 1, -1, 1, 0], ![-1, 1, -1, -1, 2], ![-1, 1, -1, -1, -2],
      ![1, -1, -1, -1, 0]],
    ![![-1, 1, -1, 1, 0], ![1, 1, 1, 1, 0], ![1, 1, -1, -1, 2], ![1, 1, -1, -1, -2],
      ![-1, 1, 1, -1, 0]]]

def dZ : Fin 5 → ℤ := ![2, 2, 2, 2, 1]

def rawZ (x : Fin 4) (y : Fin 3) (a b : Fin 5) : ℤ := ∑ k, aZ x a k * dZ k * bZ y b k

def nAZ (x : Fin 4) (a : Fin 5) : ℤ := ∑ k, aZ x a k * aZ x a k
def nBZ (y : Fin 3) (b : Fin 5) : ℤ := ∑ k, bZ y b k * bZ y b k

theorem nAZ_pos : ∀ x a, 0 < nAZ x a := by decide
theorem nBZ_pos : ∀ y b, 0 < nBZ y b := by decide

theorem aliceRaw_eq (x : Fin 4) (a : Fin 5) : aliceRaw x a = fun k => (aZ x a k : ℝ) := by
  funext k
  fin_cases x <;> fin_cases a <;> fin_cases k <;> simp [aliceRaw, aZ, e5, Pi.single_apply]

theorem bobRaw_eq (y : Fin 3) (b : Fin 5) : bobRaw y b = fun k => (bZ y b k : ℝ) / 2 := by
  funext k
  fin_cases y <;> fin_cases b <;> fin_cases k <;>
    norm_num [bobRaw, bZ, e5, emb5, c0v, c1v, hv, hpv, d0v, d1v, kv, kpv, Pi.single_apply, Fin.ext_iff]

theorem classical_finite :
    ∀ b0 b1 b2 : Fin 5, ∃ x : Fin 4, ∀ a : Fin 5,
      rawZ x 0 a b0 = 0 ∨ rawZ x 1 a b1 = 0 ∨ rawZ x 2 a b2 = 0 := by
  decide

theorem aliceRaw_dot (x : Fin 4) (a : Fin 5) :
    aliceRaw x a ⬝ᵥ aliceRaw x a = (nAZ x a : ℝ) := by
  rw [aliceRaw_eq]; simp [dotProduct, nAZ]

theorem bobRaw_dot (y : Fin 3) (b : Fin 5) :
    bobRaw y b ⬝ᵥ bobRaw y b = (nBZ y b : ℝ) / 4 := by
  rw [bobRaw_eq]; simp only [dotProduct, nBZ]; push_cast
  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _; ring

/-- The normalizing constant of `u_xa`. -/
noncomputable def cA (x : Fin 4) (a : Fin 5) : ℝ := (Real.sqrt (nAZ x a : ℝ))⁻¹
/-- The normalizing constant of `v_yb` (relative to the doubled integer vector). -/
noncomputable def cB (y : Fin 3) (b : Fin 5) : ℝ := (Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2

theorem u_eq (x : Fin 4) (a : Fin 5) : u x a = fun k => cA x a * (aZ x a k : ℝ) := by
  funext k
  have h1 := aliceRaw_dot x a
  unfold u SelfTestG5.normalize
  rw [h1, aliceRaw_eq]
  rfl

theorem v_eq (y : Fin 3) (b : Fin 5) : v y b = fun k => cB y b * (bZ y b k : ℝ) := by
  funext k
  have h1 := bobRaw_dot y b
  unfold v SelfTestG5.normalize
  rw [h1, bobRaw_eq]
  simp only [Pi.smul_apply, smul_eq_mul, cB]
  ring

theorem cA_ne (x : Fin 4) (a : Fin 5) : cA x a ≠ 0 := by
  unfold cA
  have := nAZ_pos x a
  have h : (0 : ℝ) < nAZ x a := by exact_mod_cast this
  positivity

theorem cB_ne (y : Fin 3) (b : Fin 5) : cB y b ≠ 0 := by
  unfold cB
  have := nBZ_pos y b
  have h : (0 : ℝ) < nBZ y b := by exact_mod_cast this
  have h4 : (0 : ℝ) < (nBZ y b : ℝ) / 4 := by positivity
  positivity

theorem wip_rawZ (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = cA x a * cB y b * (rawZ x y a b : ℝ) := by
  unfold wip Dmat rawZ
  rw [u_eq, v_eq]
  simp only [dotProduct, mulVec_diagonal]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have : ((![2, 2, 2, 2, 1] : Fin 5 → ℝ) k) = (dZ k : ℝ) := by
    fin_cases k <;> simp [dZ]
  rw [this]; ring

theorem win_iff (x : Fin 4) (y : Fin 3) (a b : Fin 5) : win x y a b ↔ rawZ x y a b ≠ 0 := by
  unfold win
  rw [wip_rawZ]
  have h1 := cA_ne x a
  have h2 := cB_ne y b
  constructor
  · intro h hz; apply h; rw [hz]; simp
  · intro h; have : (rawZ x y a b : ℝ) ≠ 0 := by exact_mod_cast h
    exact mul_ne_zero (mul_ne_zero h1 h2) this

/-- `2 / ‖a‖²` for Alice's integer vectors. -/
def mAZ : Fin 4 → Fin 5 → ℤ := ![![1, 1, 1, 1, 2], ![2, 1, 1, 1, 1], ![1, 1, 1, 1, 2], ![1, 1, 1, 1, 2]]
/-- `8 / ‖2b‖²` for Bob's doubled integer vectors. -/
def mBZ : Fin 3 → Fin 5 → ℤ := ![![2, 2, 2, 2, 2], ![2, 2, 1, 1, 2], ![2, 2, 1, 1, 2]]

theorem mAZ_mul : ∀ x a, mAZ x a * nAZ x a = 2 := by decide

theorem aZ_orth : ∀ x : Fin 4, ∀ i j : Fin 5,
    ∑ a, aZ x a i * aZ x a j * mAZ x a = if i = j then 2 else 0 := by decide
theorem bZ_orth : ∀ y : Fin 3, ∀ i j : Fin 5,
    ∑ b, bZ y b i * bZ y b j * mBZ y b = if i = j then 8 else 0 := by decide

theorem cA_sq (x : Fin 4) (a : Fin 5) : cA x a * cA x a = (mAZ x a : ℝ) / 2 := by
  have h := mAZ_mul x a
  have hn : (0 : ℝ) ≤ nAZ x a := by
    have : (0 : ℤ) ≤ nAZ x a := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    exact_mod_cast this
  have hr : (mAZ x a : ℝ) * nAZ x a = 2 := by exact_mod_cast h
  have hne : (nAZ x a : ℝ) ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
  unfold cA
  rw [← mul_inv, Real.mul_self_sqrt hn]
  field_simp
  linarith


theorem lose {x : Fin 4} {y : Fin 3} {a b : Fin 5} (h : rawZ x y a b = 0) : ¬ win x y a b := by
  rw [win_iff]; exact fun h' => h' h

/-- `A⋆_xa` as half an integer matrix. -/
def AIm (x : Fin 4) (a : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => aZ x a i * aZ x a j * mAZ x a

theorem Astar_int (x : Fin 4) (a : Fin 5) :
    Astar x a = (1 / 2 : ℂ) • (AIm x a).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Astar, map_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, AIm, of_apply]
  rw [u_eq]
  have h := cA_sq x a
  have : cA x a * (aZ x a i : ℝ) * (cA x a * aZ x a j) = (mAZ x a : ℝ) / 2 * (aZ x a i * aZ x a j) := by
    rw [← h]; ring
  simp only []
  rw [this]
  push_cast
  ring

theorem Astar_symm (x : Fin 4) (a : Fin 5) : (Astar x a)ᵀ = Astar x a := by
  ext i j; simp [Astar, vecMulVec_apply, mul_comm]
theorem u_orth (x : Fin 4) (i j : Fin 5) :
    ∑ a, u x a i * u x a j = if i = j then 1 else 0 := by
  have h : ∀ a, u x a i * u x a j = ((aZ x a i * aZ x a j * mAZ x a : ℤ) : ℝ) / 2 := by
    intro a
    rw [u_eq]
    push_cast
    have := cA_sq x a
    calc cA x a * (aZ x a i : ℝ) * (cA x a * aZ x a j)
        = (cA x a * cA x a) * (aZ x a i * aZ x a j) := by ring
      _ = _ := by rw [this]; ring
  simp only [h]
  rw [← Finset.sum_div]
  rw [← Int.cast_sum, aZ_orth]
  split_ifs <;> norm_num

theorem Astar_sum (x : Fin 4) : ∑ a, Astar x a = 1 := by
  ext i j
  simp only [Matrix.sum_apply, Astar, map_apply, vecMulVec_apply]
  rw [← Complex.ofReal_sum, u_orth, one_apply]
  split_ifs <;> simp


/-! ### `blockOf` algebra -/

theorem blockOf_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (X Y Z : Matrix (Fin 5) (Fin 5) ℂ)
    (h4 : X.submatrix Fin.castSucc Fin.castSucc * Y.submatrix Fin.castSucc Fin.castSucc =
      Z.submatrix Fin.castSucc Fin.castSucc) (h44 : X 4 4 * Y 4 4 = Z 4 4) :
    (blockOf X : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) * blockOf Y = blockOf Z := by
  unfold blockOf
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [← mul_kronecker_mul, h4, Matrix.one_mul, smul_mul_smul_comm, Matrix.one_mul, h44]

theorem blockOf_add {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (X Y : Matrix (Fin 5) (Fin 5) ℂ) :
    (blockOf (X + Y) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = blockOf X + blockOf Y := by
  ext p q
  rcases p with ⟨i, κ1⟩ | l <;> rcases q with ⟨j, κ2⟩ | l' <;>
    simp [blockOf, add_mul, add_smul]

theorem blockOf_one {κ ν : Type} [DecidableEq κ] [DecidableEq ν] :
    (blockOf (1 : Matrix (Fin 5) (Fin 5) ℂ) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  ext p q
  rcases p with ⟨i, κ1⟩ | l <;> rcases q with ⟨j, κ2⟩ | l' <;>
    simp [blockOf, one_apply, Fin.castSucc_inj, Prod.ext_iff, ite_and] <;> split_ifs <;> simp_all

theorem blockOf_conjTranspose {κ ν : Type} [DecidableEq κ] [DecidableEq ν]
    (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : Xᴴ = X) :
    (blockOf X : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ)ᴴ = blockOf X := by
  unfold blockOf
  rw [fromBlocks_conjTranspose]
  have h44 : star (X 4 4) = X 4 4 := by
    have := congrFun (congrFun hX 4) 4; simpa [conjTranspose_apply] using this
  have hsub : (X.submatrix Fin.castSucc Fin.castSucc)ᴴ = X.submatrix Fin.castSucc Fin.castSucc := by
    rw [conjTranspose_submatrix, hX]
  simp only [conjTranspose_zero, conjTranspose_kronecker, hsub, conjTranspose_one,
    conjTranspose_smul, h44]

theorem coordProj_eq {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (i : Fin 5) :
    (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) =
      blockOf (Matrix.single i i (1 : ℂ)) := rfl

theorem sum_coordProj {κ ν : Type} [DecidableEq κ] [DecidableEq ν] :
    ∑ i : Fin 5, (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  simp only [coordProj_eq]
  rw [Fin.sum_univ_five, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_one]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

theorem coordProj_herm {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (i : Fin 5) :
    (coordProj i : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ)ᴴ = coordProj i := by
  rw [coordProj_eq, blockOf_conjTranspose]
  rw [conjTranspose_single, star_one]

theorem sum_blockOf_Astar {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (x : Fin 4) :
    ∑ a : Fin 5, (blockOf (Astar x a) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 1 := by
  rw [Fin.sum_univ_five, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_add, ← blockOf_one]
  congr 1
  rw [← Astar_sum x, Fin.sum_univ_five]

/-! ### The coordinate-level hypotheses -/

/-- The coordinate space `(ℂ⁴ ⊗ K) ⊕ L`. -/
abbrev XS (k l : ℕ) := (Fin 4 × Fin k) ⊕ Fin l

/-- Everything the proof of Lemma C.2 uses, in the coordinates of Lemma C.1. -/
structure CoordHyp {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ)
    (Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ)
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) : Prop where
  zero : ∀ x y a b, ¬ win x y a b →
    (jointOp (At x a) (Bt y b) : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0
  faithA : ∀ X : Matrix (XS kA lA) (XS kA lA) ℂ,
    (aliceOp X : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0 → X = 0
  faithB : ∀ Y : Matrix (XS kB lB) (XS kB lB) ℂ,
    (bobOp Y : Matrix ((XS kA lA × XS kB lB) × ιE) _ ℂ) *ᵥ c3vec η ϕ = 0 → Y = 0
  sumA : ∀ x, ∑ a, At x a = 1
  sumB : ∀ y, ∑ b, Bt y b = 1
  herA : ∀ x a, (At x a)ᴴ = At x a
  herB : ∀ y b, (Bt y b)ᴴ = Bt y b
  knownA : ∀ x a, (x.val ≤ 1 ∨ a.val ≤ 1) → At x a = blockOf (Astar x a)
  knownB : ∀ i, Bt 0 i = coordProj i

section UseHyp

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

/-- Alice's effects against Bob's labels. -/
theorem GA (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b : Fin 5) (hl : ¬ win x 0 a b) :
    At x a * coordProj b = 0 := by
  apply H.faithA
  rw [aliceOp_mul, ← mulVec_mulVec, coordProj_eq,
    transpose_trick η ϕ _ (by rw [transpose_single]), mulVec_mulVec, aliceOp_bobOp,
    ← coordProj_eq, ← H.knownB]
  exact H.zero x 0 a b hl

/-- Bob's effects against Alice's known effects. -/
theorem GB (H : CoordHyp At Bt η ϕ) (x : Fin 4) (y : Fin 3) (a b : Fin 5)
    (hk : x.val ≤ 1 ∨ a.val ≤ 1) (hl : ¬ win x y a b) :
    Bt y b * blockOf (Astar x a) = 0 := by
  apply H.faithB
  rw [bobOp_mul, ← mulVec_mulVec, ← transpose_trick η ϕ (Astar x a) (Astar_symm x a),
    mulVec_mulVec, bobOp_aliceOp, ← H.knownA x a hk]
  exact H.zero x y a b hl

/-- A pair of effects supported in `Π` whose other effects are orthogonal to `Π` sums to `Π`. -/
theorem pair_sum {n : Type} [Fintype n] [DecidableEq n] (E : Fin 5 → Matrix n n ℂ) (Pp : Matrix n n ℂ)
    (s1 s2 : Fin 5) (hne : s1 ≠ s2) (hsum : ∑ t, E t = 1) (hE : ∀ t, (E t)ᴴ = E t) (hPp : Ppᴴ = Pp)
    (h1 : E s1 * Pp = E s1) (h2 : E s2 * Pp = E s2) (h0 : ∀ t, t ≠ s1 → t ≠ s2 → E t * Pp = 0) :
    E s1 + E s2 = Pp := by
  have : (∑ t, E t) * Pp = E s1 + E s2 := by
    rw [Finset.sum_mul, Fintype.sum_eq_add s1 s2 hne (fun t ht => h0 t ht.1 ht.2), h1, h2]
  rw [hsum, Matrix.one_mul] at this
  rw [this]

end UseHyp

/-! ### Numerical matrices for Bob's pair supports -/

def hZ : Fin 5 → ℤ := ![-1, 1, -1, -1, 0]
def kZ : Fin 5 → ℤ := ![1, 1, -1, -1, 0]
def HZ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => hZ i * hZ j + if i = 4 ∧ j = 4 then 4 else 0
def KZ : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => kZ i * kZ j + if i = 4 ∧ j = 4 then 4 else 0

/-- `hhᵀ + e₄e₄ᵀ`. -/
noncomputable def HH : Matrix (Fin 5) (Fin 5) ℂ := (1 / 4 : ℂ) • HZ.map (Int.cast : ℤ → ℂ)
/-- `kkᵀ + e₄e₄ᵀ`. -/
noncomputable def KK : Matrix (Fin 5) (Fin 5) ℂ := (1 / 4 : ℂ) • KZ.map (Int.cast : ℤ → ℂ)

theorem numeric_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi Zi : Matrix (Fin 5) (Fin 5) ℤ)
    (h4 : Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc =
      Zi.submatrix Fin.castSucc Fin.castSucc) (h44 : Xi 4 4 * Yi 4 4 = Zi 4 4) :
    (blockOf ((1 / 2 : ℂ) • Xi.map (Int.cast : ℤ → ℂ)) :
        Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf ((1 / 2 : ℂ) • Yi.map (Int.cast : ℤ → ℂ)) =
      blockOf ((1 / 4 : ℂ) • Zi.map (Int.cast : ℤ → ℂ)) := by
  apply blockOf_mul
  · ext i j
    have := congrFun (congrFun h4 i) j
    simp only [mul_apply, submatrix_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
    have hc : ((∑ k, Xi (Fin.castSucc i) (Fin.castSucc k) * Yi (Fin.castSucc k) (Fin.castSucc j) : ℤ) : ℂ)
        = (Zi (Fin.castSucc i) (Fin.castSucc j) : ℂ) := by exact_mod_cast this
    push_cast at hc
    rw [← hc, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  · simp only [Matrix.smul_apply, map_apply, smul_eq_mul]
    have hc : ((Xi 4 4 * Yi 4 4 : ℤ) : ℂ) = (Zi 4 4 : ℂ) := by exact_mod_cast h44
    push_cast at hc
    rw [← hc]; ring

theorem sum3_int (x : Fin 4) (a b c : Fin 5) :
    Astar x a + Astar x b + Astar x c =
      (1 / 2 : ℂ) • (AIm x a + AIm x b + AIm x c).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Astar_int, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  push_cast; ring

theorem PW_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :
    (blockOf (Astar 0 0 + Astar 0 3 + Astar 0 4) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 1 0 + Astar 1 2 + Astar 1 3) = blockOf HH ∧
    (blockOf (Astar 1 0 + Astar 1 2 + Astar 1 3) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 0 0 + Astar 0 3 + Astar 0 4) = blockOf HH := by
  rw [sum3_int, sum3_int, HH]
  exact ⟨numeric_mul _ _ _ (by decide) (by decide), numeric_mul _ _ _ (by decide) (by decide)⟩

theorem QW_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :
    (blockOf (Astar 0 1 + Astar 0 3 + Astar 0 4) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 1 0 + Astar 1 1 + Astar 1 3) = blockOf KK ∧
    (blockOf (Astar 1 0 + Astar 1 1 + Astar 1 3) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (Astar 0 1 + Astar 0 3 + Astar 0 4) = blockOf KK := by
  rw [sum3_int, sum3_int, KK]
  exact ⟨numeric_mul _ _ _ (by decide) (by decide), numeric_mul _ _ _ (by decide) (by decide)⟩

theorem HH_herm : HHᴴ = HH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [HH, HZ, hZ, conjTranspose_apply]

theorem KK_herm : KKᴴ = KK := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [KK, KZ, kZ, conjTranspose_apply]

section Pairs

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem alice_supp (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b1 b2 : Fin 5) (hne : b1 ≠ b2)
    (hz : ∀ b, b ≠ b1 → b ≠ b2 → rawZ x 0 a b = 0) :
    At x a * (coordProj b1 + coordProj b2) = At x a := by
  conv_rhs => rw [← Matrix.mul_one (At x a), ← sum_coordProj, Finset.mul_sum,
    Fintype.sum_eq_add b1 b2 hne (fun b hb => GA H x a b (lose (hz b hb.1 hb.2)))]
  rw [Matrix.mul_add]

theorem alice_orth (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b1 b2 : Fin 5)
    (hz : rawZ x 0 a b1 = 0 ∧ rawZ x 0 a b2 = 0) :
    At x a * (coordProj b1 + coordProj b2) = 0 := by
  rw [Matrix.mul_add, GA H x a b1 (lose hz.1), GA H x a b2 (lose hz.2), add_zero]

theorem bob_expand (H : CoordHyp At Bt η ϕ) (x : Fin 4) (y : Fin 3) (b : Fin 5) :
    Bt y b = ∑ a, Bt y b * blockOf (Astar x a) := by
  rw [← Finset.mul_sum, sum_blockOf_Astar, Matrix.mul_one]

theorem bob_supp (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x.val ≤ 1) (y : Fin 3) (b : Fin 5)
    (a1 a2 a3 : Fin 5) (hd : a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3)
    (hl : ∀ a, a ≠ a1 → a ≠ a2 → a ≠ a3 → rawZ x y a b = 0) :
    Bt y b * blockOf (Astar x a1 + Astar x a2 + Astar x a3) = Bt y b := by
  rw [blockOf_add, blockOf_add, Matrix.mul_add, Matrix.mul_add]
  conv_rhs => rw [bob_expand H x y b]
  rw [← Finset.sum_subset (Finset.subset_univ {a1, a2, a3})]
  · rw [Finset.sum_insert (by simp [hd.1, hd.2.1]), Finset.sum_pair hd.2.2, add_assoc]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact GB H x y a b (Or.inl hx) (lose (hl a ha.1 ha.2.1 ha.2.2))

theorem bob_orth (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x.val ≤ 1) (y : Fin 3) (b : Fin 5)
    (a1 a2 a3 : Fin 5) (hl : rawZ x y a1 b = 0 ∧ rawZ x y a2 b = 0 ∧ rawZ x y a3 b = 0) :
    Bt y b * blockOf (Astar x a1 + Astar x a2 + Astar x a3) = 0 := by
  rw [blockOf_add, blockOf_add, Matrix.mul_add, Matrix.mul_add,
    GB H x y a1 b (Or.inl hx) (lose hl.1), GB H x y a2 b (Or.inl hx) (lose hl.2.1),
    GB H x y a3 b (Or.inl hx) (lose hl.2.2)]
  simp

theorem herm_cP2 (b1 b2 : Fin 5) :
    ((coordProj b1 + coordProj b2 : Matrix (XS kA lA) (XS kA lA) ℂ))ᴴ = coordProj b1 + coordProj b2 := by
  rw [conjTranspose_add, coordProj_herm, coordProj_herm]

/-- Alice's pair `{2,3}` at question two acts on `e₀K ⊕ L`. -/
theorem pairA2 (H : CoordHyp At Bt η ϕ) :
    (At 2 2 * (coordProj 0 + coordProj 4) = At 2 2) ∧ (At 2 3 * (coordProj 0 + coordProj 4) = At 2 3) ∧
    At 2 2 + At 2 3 = coordProj 0 + coordProj 4 := by
  have h2 := alice_supp H 2 2 0 4 (by decide) (by decide)
  have h3 := alice_supp H 2 3 0 4 (by decide) (by decide)
  refine ⟨h2, h3, pair_sum (At 2) _ 2 3 (by decide) (H.sumA 2) (H.herA 2) (herm_cP2 0 4) h2 h3 ?_⟩
  intro t h1 h2'
  apply alice_orth H
  revert t; decide

/-- Alice's pair `{2,3}` at question three acts on `e₂K ⊕ L`. -/
theorem pairA3 (H : CoordHyp At Bt η ϕ) :
    (At 3 2 * (coordProj 2 + coordProj 4) = At 3 2) ∧ (At 3 3 * (coordProj 2 + coordProj 4) = At 3 3) ∧
    At 3 2 + At 3 3 = coordProj 2 + coordProj 4 := by
  have h2 := alice_supp H 3 2 2 4 (by decide) (by decide)
  have h3 := alice_supp H 3 3 2 4 (by decide) (by decide)
  refine ⟨h2, h3, pair_sum (At 3) _ 2 3 (by decide) (H.sumA 3) (H.herA 3) (herm_cP2 2 4) h2 h3 ?_⟩
  intro t h1 h2'
  apply alice_orth H
  revert t; decide

/-- Bob's pair `{2,3}` at question one acts on `hK ⊕ L`. -/
theorem pairB1 (H : CoordHyp At Bt η ϕ) :
    (Bt 1 2 * blockOf HH = Bt 1 2) ∧ (Bt 1 3 * blockOf HH = Bt 1 3) ∧ Bt 1 2 + Bt 1 3 = blockOf HH := by
  have hs : ∀ b, (rawZ 0 1 1 b = 0 ∧ rawZ 0 1 2 b = 0 ∧ rawZ 1 1 1 b = 0 ∧ rawZ 1 1 4 b = 0) →
      Bt 1 b * blockOf HH = Bt 1 b := by
    intro b hb
    rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_supp H 0 (by decide) 1 b 0 3 4 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all),
      bob_supp H 1 (by decide) 1 b 0 2 3 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all)]
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  refine ⟨h2, h3, pair_sum (Bt 1) _ 2 3 (by decide) (H.sumB 1) (H.herB 1)
    (blockOf_conjTranspose _ HH_herm) h2 h3 ?_⟩
  intro t h1 h2'
  have ht : t = 0 ∨ t = 1 ∨ t = 4 := by clear hs h2 h3; revert t; decide
  rcases ht with rfl | rfl | rfl
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 1 0 0 3 4 (by decide), Matrix.zero_mul]
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 1 1 0 3 4 (by decide), Matrix.zero_mul]
  · rw [← (PW_mul (κ := Fin kB) (ν := Fin lB)).2, ← Matrix.mul_assoc,
      bob_orth H 1 (by decide) 1 4 0 2 3 (by decide), Matrix.zero_mul]

/-- Bob's pair `{2,3}` at question two acts on `kK ⊕ L`. -/
theorem pairB2 (H : CoordHyp At Bt η ϕ) :
    (Bt 2 2 * blockOf KK = Bt 2 2) ∧ (Bt 2 3 * blockOf KK = Bt 2 3) ∧ Bt 2 2 + Bt 2 3 = blockOf KK := by
  have hs : ∀ b, (rawZ 0 2 0 b = 0 ∧ rawZ 0 2 2 b = 0 ∧ rawZ 1 2 2 b = 0 ∧ rawZ 1 2 4 b = 0) →
      Bt 2 b * blockOf KK = Bt 2 b := by
    intro b hb
    rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_supp H 0 (by decide) 2 b 1 3 4 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all),
      bob_supp H 1 (by decide) 2 b 0 1 3 (by decide) (fun a h1 h2 h3 => by
        fin_cases a <;> simp_all)]
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  refine ⟨h2, h3, pair_sum (Bt 2) _ 2 3 (by decide) (H.sumB 2) (H.herB 2)
    (blockOf_conjTranspose _ KK_herm) h2 h3 ?_⟩
  intro t h1 h2'
  have ht : t = 0 ∨ t = 1 ∨ t = 4 := by clear hs h2 h3; revert t; decide
  rcases ht with rfl | rfl | rfl
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 2 0 1 3 4 (by decide), Matrix.zero_mul]
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).2, ← Matrix.mul_assoc,
      bob_orth H 1 (by decide) 2 1 0 1 3 (by decide), Matrix.zero_mul]
  · rw [← (QW_mul (κ := Fin kB) (ν := Fin lB)).1, ← Matrix.mul_assoc,
      bob_orth H 0 (by decide) 2 4 1 3 4 (by decide), Matrix.zero_mul]

end Pairs

/-! ### Pair coordinates and conditional vectors -/

section PairCoord

theorem kron3_apply {m m' n n' ιE : Type} [Fintype m'] [Fintype n'] [Fintype ιE] [DecidableEq ιE]
    (P : Matrix m m' ℂ) (Q : Matrix n n' ℂ) (v : (m' × n') × ιE → ℂ) (p : m) (q : n) (e : ιE) :
    (((P ⊗ₖ Q) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) ((p, q), e) =
      ∑ p', ∑ q', P p p' * Q q q' * v ((p', q'), e) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The conditional vector `c η ⊕ ϕ` on `(K_A ⊕ L_A) ⊗ (K_B ⊕ L_B) ⊗ H_E`. -/
def zvec {kA lA kB lB : ℕ} {ιE : Type} (c : ℂ) (η : (Fin kA × Fin kB) × ιE → ℂ)
    (ϕ : (Fin lA × Fin lB) × ιE → ℂ) : ((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE → ℂ
  | ((Sum.inl p, Sum.inl q), e) => c * η ((p, q), e)
  | ((Sum.inr p, Sum.inr q), e) => ϕ ((p, q), e)
  | _ => 0

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem pc_star {k l : ℕ} (w : Fin 4 → ℝ) (r : Fin k ⊕ Fin l) (p : (Fin 4 × Fin k) ⊕ Fin l) :
    star (pairCoord (k := k) (l := l) w r p) = pairCoord (k := k) (l := l) w r p := by
  rcases r with a | l1 <;> rcases p with ⟨i, b⟩ | l2 <;> simp only [pairCoord, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
    one_apply, star_zero]
  · split_ifs <;> simp [Complex.conj_ofReal]
  · split_ifs <;> simp

theorem pairCoord_mul_conj {k l : ℕ} (w : Fin 4 → ℝ) (hw : ∑ i, w i * w i = 1) :
    pairCoord (k := k) (l := l) w * (pairCoord (k := k) (l := l) w)ᴴ = 1 := by
  ext r r'
  simp only [mul_apply, conjTranspose_apply, pc_star]
  rcases r with a | l1 <;> rcases r' with b | l2 <;>
    simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, mul_one]
  case inl.inl =>
    by_cases h : a = b
    · subst h
      have : ∑ x : Fin 4, ((w x : ℂ) * (w x : ℂ)) = ((∑ i, w i * w i : ℝ) : ℂ) := by push_cast; rfl
      simp only [if_true, this, hw]; simp
    · simp [h, Ne.symm h]

theorem conj_pairCoord_mul {k l : ℕ} (w : Fin 4 → ℝ) :
    (pairCoord (k := k) (l := l) w)ᴴ * pairCoord (k := k) (l := l) w =
      Matrix.fromBlocks ((Matrix.of fun i j => ((w i * w j : ℝ) : ℂ)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
        0 0 1 := by
  ext p p'
  simp only [mul_apply, conjTranspose_apply, pc_star]
  rcases p with ⟨i, a⟩ | l1 <;> rcases p' with ⟨j, b⟩ | l2 <;>
    simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_apply, ite_mul, mul_ite,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, kroneckerMap_apply,
      mul_one]
  case inl.inl =>
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  case inr.inr =>
    by_cases h : l1 = l2
    · subst h; simp
    · simp [h, Ne.symm h]

theorem pcz (w v : Fin 4 → ℝ) (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    ((pairCoord (k := kA) (l := lA) w ⊗ₖ pairCoord (k := kB) (l := lB) v) ⊗ₖ
        (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (∑ i, ((w i * v i : ℝ) : ℂ)) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [kron3_apply]
  rcases p with a | l <;> rcases q with b | l'
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, mul_zero, c3vec, zvec,
      Finset.sum_const_zero, add_zero, ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_ite_irrel]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    push_cast; ring
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

end PairCoord

section PairFacts

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem conj_pc_eq {k l : ℕ} (w : Fin 4 → ℝ) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (h4 : ∀ i j : Fin 4, X i.castSucc j.castSucc = ((w i * w j : ℝ) : ℂ)) (h44 : X 4 4 = 1) :
    (pairCoord (k := k) (l := l) w)ᴴ * pairCoord (k := k) (l := l) w = blockOf X := by
  rw [conj_pairCoord_mul]
  unfold blockOf
  rw [h44, one_smul]
  congr 2
  ext i j; simp [h4]

theorem unit_e40 : ∑ i, e4 0 i * e4 0 i = 1 := by simp [e4, Fin.sum_univ_four]
theorem unit_e42 : ∑ i, e4 2 i * e4 2 i = 1 := by simp [e4, Fin.sum_univ_four]
theorem unit_hv : ∑ i, hv i * hv i = 1 := by
  rw [Fin.sum_univ_four]
  show (-1 / 2 : ℝ) * (-1 / 2) + 1 / 2 * (1 / 2) + -1 / 2 * (-1 / 2) + -1 / 2 * (-1 / 2) = 1
  norm_num
theorem unit_kv : ∑ i, kv i * kv i = 1 := by
  rw [Fin.sum_univ_four]
  show (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * (1 / 2) + -1 / 2 * (-1 / 2) + -1 / 2 * (-1 / 2) = 1
  norm_num

theorem PiA2 {k l : ℕ} : (pairCoord (k := k) (l := l) (e4 0))ᴴ * pairCoord (k := k) (l := l) (e4 0) =
    coordProj 0 + coordProj 4 := by
  rw [coordProj_eq, coordProj_eq, ← blockOf_add]
  apply conj_pc_eq
  · intro i j; fin_cases i <;> fin_cases j <;> simp [e4, Matrix.single_apply, Pi.single_apply]
  · simp [Matrix.single_apply]

theorem PiA3 {k l : ℕ} : (pairCoord (k := k) (l := l) (e4 2))ᴴ * pairCoord (k := k) (l := l) (e4 2) =
    coordProj 2 + coordProj 4 := by
  rw [coordProj_eq, coordProj_eq, ← blockOf_add]
  apply conj_pc_eq
  · intro i j; fin_cases i <;> fin_cases j <;> simp [e4, Matrix.single_apply, Pi.single_apply]
  · simp [Matrix.single_apply]

theorem HZ_sub : ∀ i j : Fin 4, HZ i.castSucc j.castSucc = hZ i.castSucc * hZ j.castSucc := by decide
theorem KZ_sub : ∀ i j : Fin 4, KZ i.castSucc j.castSucc = kZ i.castSucc * kZ j.castSucc := by decide
theorem hv_hZ : ∀ i : Fin 4, (hv i : ℝ) = (hZ i.castSucc : ℝ) / 2 := by
  intro i; fin_cases i
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
theorem kv_kZ : ∀ i : Fin 4, (kv i : ℝ) = (kZ i.castSucc : ℝ) / 2 := by
  intro i; fin_cases i
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
theorem HZ44 : HZ 4 4 = 4 := by decide
theorem KZ44 : KZ 4 4 = 4 := by decide

theorem PiB1 {k l : ℕ} : (pairCoord (k := k) (l := l) hv)ᴴ * pairCoord (k := k) (l := l) hv = blockOf HH := by
  apply conj_pc_eq
  · intro i j
    simp only [HH, Matrix.smul_apply, map_apply, smul_eq_mul, HZ_sub, hv_hZ]
    push_cast; ring
  · simp only [HH, Matrix.smul_apply, map_apply, smul_eq_mul, HZ44]; norm_num

theorem PiB2 {k l : ℕ} : (pairCoord (k := k) (l := l) kv)ᴴ * pairCoord (k := k) (l := l) kv = blockOf KK := by
  apply conj_pc_eq
  · intro i j
    simp only [KK, Matrix.smul_apply, map_apply, smul_eq_mul, KZ_sub, kv_kZ]
    push_cast; ring
  · simp only [KK, Matrix.smul_apply, map_apply, smul_eq_mul, KZ44]; norm_num

end PairFacts

section ZFaith

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem omegaL_A (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ) (hc : c ≠ 0)
    (r : Fin kA ⊕ Fin lA) (j : Fin 4) (κ : Fin kB) (e : ιE) :
    (pairCoord (k := kA) (l := lA) (e4 0) *ᵥ fun p' => c3vec η ϕ ((p', Sum.inl (j, κ)), e)) r =
      (if j = 0 then c⁻¹ else 0) * zvec c η ϕ ((r, Sum.inl κ), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      c3vec, zvec, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    fin_cases j <;> simp [e4, hc]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]

theorem omegaR_A (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ)
    (r : Fin kA ⊕ Fin lA) (l' : Fin lB) (e : ιE) :
    (pairCoord (k := kA) (l := lA) (e4 0) *ᵥ fun p' => c3vec η ϕ ((p', Sum.inr l'), e)) r =
      zvec c η ϕ ((r, Sum.inr l'), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

theorem omegaL_B (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ) (hc : c ≠ 0)
    (r : Fin kB ⊕ Fin lB) (j : Fin 4) (κ : Fin kA) (e : ιE) :
    (pairCoord (k := kB) (l := lB) (e4 0) *ᵥ fun q' => c3vec η ϕ ((Sum.inl (j, κ), q'), e)) r =
      (if j = 0 then c⁻¹ else 0) * zvec c η ϕ ((Sum.inl κ, r), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp only [pairCoord, Fintype.sum_sum_type, Fintype.sum_prod_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      c3vec, zvec, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    fin_cases j <;> simp [e4, hc, eq_comm]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]

theorem omegaR_B (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) (c : ℂ)
    (r : Fin kB ⊕ Fin lB) (l' : Fin lA) (e : ιE) :
    (pairCoord (k := kB) (l := lB) (e4 0) *ᵥ fun q' => c3vec η ϕ ((Sum.inr l', q'), e)) r =
      zvec c η ϕ ((Sum.inr l', r), e) := by
  simp only [mulVec, dotProduct]
  rcases r with a | l
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec]
  · simp [pairCoord, Fintype.sum_sum_type, c3vec, zvec, one_apply]

end ZFaith

section ZFaith2

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

/-- The conditional vector `c η ⊕ ϕ` is faithful for Alice. -/
theorem zfaithA (H : CoordHyp At Bt η ϕ) (c : ℂ) (hc : c ≠ 0)
    (Y : Matrix (Fin kA ⊕ Fin lA) (Fin kA ⊕ Fin lA) ℂ)
    (h : (aliceOp Y : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec c η ϕ = 0) : Y = 0 := by
  set pc := pairCoord (k := kA) (l := lA) (e4 0) with hpc
  have hX : pcᴴ * Y * pc = 0 := by
    apply H.faithA
    funext ⟨⟨p, q⟩, e⟩
    rw [aliceOp_apply, Pi.zero_apply]
    show ((pcᴴ * Y * pc) *ᵥ (fun p' => c3vec η ϕ ((p', q), e))) p = 0
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rcases q with ⟨j, κ⟩ | l'
    · have h1 : pc *ᵥ (fun p' => c3vec η ϕ ((p', Sum.inl (j, κ)), e)) =
          (if j = 0 then c⁻¹ else 0) • (fun r => zvec c η ϕ ((r, Sum.inl κ), e)) := by
        funext r; rw [hpc, omegaL_A η ϕ c hc]; rfl
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((r, Sum.inl κ), e)) = 0 := by
        funext r
        have := congrFun h ((r, Sum.inl κ), e)
        rw [aliceOp_apply] at this
        exact this
      rw [h1, mulVec_smul, h2, smul_zero, mulVec_zero, Pi.zero_apply]
    · have h1 : pc *ᵥ (fun p' => c3vec η ϕ ((p', Sum.inr l'), e)) =
          (fun r => zvec c η ϕ ((r, Sum.inr l'), e)) := by
        funext r; rw [hpc, omegaR_A η ϕ c]
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((r, Sum.inr l'), e)) = 0 := by
        funext r
        have := congrFun h ((r, Sum.inr l'), e)
        rw [aliceOp_apply] at this
        exact this
      rw [h1, h2, mulVec_zero, Pi.zero_apply]
  have hpp : pc * pcᴴ = 1 := pairCoord_mul_conj _ unit_e40
  calc Y = (pc * pcᴴ) * Y * (pc * pcᴴ) := by rw [hpp, Matrix.one_mul, Matrix.mul_one]
    _ = pc * (pcᴴ * Y * pc) * pcᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

/-- The conditional vector `c η ⊕ ϕ` is faithful for Bob. -/
theorem zfaithB (H : CoordHyp At Bt η ϕ) (c : ℂ) (hc : c ≠ 0)
    (Y : Matrix (Fin kB ⊕ Fin lB) (Fin kB ⊕ Fin lB) ℂ)
    (h : (bobOp Y : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec c η ϕ = 0) : Y = 0 := by
  set pc := pairCoord (k := kB) (l := lB) (e4 0) with hpc
  have hX : pcᴴ * Y * pc = 0 := by
    apply H.faithB
    funext ⟨⟨p, q⟩, e⟩
    rw [bobOp_apply, Pi.zero_apply]
    show ((pcᴴ * Y * pc) *ᵥ (fun q' => c3vec η ϕ ((p, q'), e))) q = 0
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rcases p with ⟨j, κ⟩ | l'
    · have h1 : pc *ᵥ (fun q' => c3vec η ϕ ((Sum.inl (j, κ), q'), e)) =
          (if j = 0 then c⁻¹ else 0) • (fun r => zvec c η ϕ ((Sum.inl κ, r), e)) := by
        funext r; rw [hpc, omegaL_B η ϕ c hc]; rfl
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((Sum.inl κ, r), e)) = 0 := by
        funext r
        have := congrFun h ((Sum.inl κ, r), e)
        rw [bobOp_apply] at this
        exact this
      rw [h1, mulVec_smul, h2, smul_zero, mulVec_zero, Pi.zero_apply]
    · have h1 : pc *ᵥ (fun q' => c3vec η ϕ ((Sum.inr l', q'), e)) =
          (fun r => zvec c η ϕ ((Sum.inr l', r), e)) := by
        funext r; rw [hpc, omegaR_B η ϕ c]
      have h2 : Y *ᵥ (fun r => zvec c η ϕ ((Sum.inr l', r), e)) = 0 := by
        funext r
        have := congrFun h ((Sum.inr l', r), e)
        rw [bobOp_apply] at this
        exact this
      rw [h1, h2, mulVec_zero, Pi.zero_apply]
  have hpp : pc * pcᴴ = 1 := pairCoord_mul_conj _ unit_e40
  calc Y = (pc * pcᴴ) * Y * (pc * pcᴴ) := by rw [hpp, Matrix.one_mul, Matrix.mul_one]
    _ = pc * (pcᴴ * Y * pc) * pcᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul]

end ZFaith2

section Binary

variable {P Q ιE : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype ιE] [DecidableEq ιE]

/-- Equal (or, after complementing, opposite) binary outcomes on `z`. -/
theorem binary (z : (P × Q) × ιE → ℂ) (E1 E2 : Matrix P P ℂ) (F1 F2 : Matrix Q Q ℂ)
    (hE : E1 + E2 = 1) (hF : F1 + F2 = 1)
    (h12 : (jointOp E1 F2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0)
    (h21 : (jointOp E2 F1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0) :
    (aliceOp (E1 - E2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp (F1 - F2) *ᵥ z ∧
    (aliceOp (E1 * E2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0 ∧
    (bobOp (F1 * F2) : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = 0 := by
  have a1 : (aliceOp E1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp F1 *ᵥ z := by
    have e1 : (aliceOp E1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F1 *ᵥ z + jointOp E1 F2 *ᵥ z := by
      rw [← aliceOp_bobOp, ← aliceOp_bobOp, ← add_mulVec, ← Matrix.mul_add, ← bobOp_add, hF,
        bobOp_one, Matrix.mul_one]
    have e2 : (bobOp F1 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F1 *ᵥ z + jointOp E2 F1 *ᵥ z := by
      rw [← bobOp_aliceOp, ← bobOp_aliceOp, ← add_mulVec, ← Matrix.mul_add, ← aliceOp_add, hE,
        aliceOp_one, Matrix.mul_one]
    rw [e1, e2, h12, h21]
  have a2 : (aliceOp E2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z = bobOp F2 *ᵥ z := by
    have e1 : (aliceOp E2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E2 F1 *ᵥ z + jointOp E2 F2 *ᵥ z := by
      rw [← aliceOp_bobOp, ← aliceOp_bobOp, ← add_mulVec, ← Matrix.mul_add, ← bobOp_add, hF,
        bobOp_one, Matrix.mul_one]
    have e2 : (bobOp F2 : Matrix ((P × Q) × ιE) _ ℂ) *ᵥ z =
        jointOp E1 F2 *ᵥ z + jointOp E2 F2 *ᵥ z := by
      rw [← bobOp_aliceOp, ← bobOp_aliceOp, ← add_mulVec, ← Matrix.mul_add, ← aliceOp_add, hE,
        aliceOp_one, Matrix.mul_one]
    rw [e1, e2, h12, h21]
  refine ⟨?_, ?_, ?_⟩
  · rw [aliceOp_sub, bobOp_sub, sub_mulVec, sub_mulVec, a1, a2]
  · rw [aliceOp_mul, ← mulVec_mulVec, a2, mulVec_mulVec, aliceOp_bobOp, h12]
  · rw [bobOp_mul, ← mulVec_mulVec, ← a2, mulVec_mulVec, bobOp_aliceOp, h21]

end Binary

theorem restrict_zero {A A' B B' ιE : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype ιE] [DecidableEq ιE]
    (pa : Matrix A' A ℂ) (pb : Matrix B' B ℂ) (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hX : X * (paᴴ * pa) = X) (hY : Y * (pbᴴ * pb) = Y) (v : (A × B) × ιE → ℂ) :
    (jointOp (pa * X * paᴴ) (pb * Y * pbᴴ) : Matrix ((A' × B') × ιE) _ ℂ) *ᵥ
        (((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) =
      ((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ((jointOp X Y : Matrix ((A × B) × ιE) _ ℂ) *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec]
  congr 1
  unfold jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · congr 1
    · rw [Matrix.mul_assoc, Matrix.mul_assoc pa X, hX]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc pb Y, hY]

theorem c21 : ∑ i, ((e4 0 i * hv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((1 : ℝ) * (-1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((0 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring
theorem c31 : ∑ i, ((e4 2 i * hv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((0 : ℝ) * (-1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((1 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring
theorem c22 : ∑ i, ((e4 0 i * kv i : ℝ) : ℂ) = 1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((1 : ℝ) * (1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((0 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = 1 / 2
  push_cast; ring
theorem c32 : ∑ i, ((e4 2 i * kv i : ℝ) : ℂ) = -1 / 2 := by
  rw [Fin.sum_univ_four]
  show (((0 : ℝ) * (1 / 2) : ℝ) : ℂ) + ((0 * (1 / 2) : ℝ) : ℂ) + ((1 * (-1 / 2) : ℝ) : ℂ) +
    ((0 * (-1 / 2) : ℝ) : ℂ) = -1 / 2
  push_cast; ring

/-! ### Algebraic helpers for the binary differences -/

theorem refl_of_proj {n : Type} [Fintype n] [DecidableEq n] (E1 E2 : Matrix n n ℂ)
    (h1 : E1 + E2 = 1) (h2 : E1 * E2 = 0) : (E1 - E2) * (E1 - E2) = 1 := by
  have hE2 : E2 = 1 - E1 := by rw [← h1]; abel
  subst hE2
  have hsq : E1 * E1 = E1 := by
    have := h2; rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this; exact this.symm
  simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, hsq]
  abel

/-- `J = (−I_K) ⊕ I_L`. -/
def Jm (k l : ℕ) : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ := Matrix.fromBlocks (-1) 0 0 1

theorem block_form {k l : ℕ} (R : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ)
    (hJ : R * Jm k l + Jm k l * R = 0) (hH : Rᴴ = R) (hR : R * R = 1) :
    ∃ U : Matrix (Fin k) (Fin l) ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ R = swapBlock U := by
  rw [← fromBlocks_toBlocks R] at hJ hH hR ⊢
  set A := R.toBlocks₁₁
  set B := R.toBlocks₁₂
  set C := R.toBlocks₂₁
  set D := R.toBlocks₂₂
  unfold Jm at hJ
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero,
    fromBlocks_inj] at hJ
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    Matrix.one_mul, Matrix.zero_mul] at hJ
  obtain ⟨hA, -, -, hD⟩ := hJ
  have hA0 : A = 0 := by
    have : (2 : ℂ) • A = 0 := by rw [two_smul, ← neg_neg (A + A), neg_add, hA, neg_zero]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hD0 : D = 0 := by
    have : (2 : ℂ) • D = 0 := by rw [two_smul]; exact hD
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  rw [fromBlocks_conjTranspose, fromBlocks_inj] at hH
  have hC : C = Bᴴ := hH.2.2.1.symm
  rw [hA0, hD0, hC] at hR
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hR
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at hR
  refine ⟨B, hR.1, hR.2.2.2, ?_⟩
  rw [hA0, hD0, hC]
  rfl

section JAct

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]

theorem JA_zvec (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    (aliceOp (Jm kA lA) : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = zvec (-1 / 2) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [aliceOp_apply]
  rcases p with a | l <;> rcases q with b | l' <;>
    simp [Jm, Fintype.sum_sum_type, zvec, one_apply] <;> ring

theorem JB_zvec (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ) :
    (bobOp (Jm kB lB) : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = zvec (-1 / 2) η ϕ := by
  funext ⟨⟨p, q⟩, e⟩
  rw [bobOp_apply]
  rcases p with a | l <;> rcases q with b | l' <;>
    simp [Jm, Fintype.sum_sum_type, zvec, one_apply] <;> ring

end JAct

/-- A Hermitian operator supported in a Hermitian `Π = p†p` with `pp† = 1` is `p†(pXp†)p`. -/
theorem unproject {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (X : Matrix n n ℂ) (hX : Xᴴ = X) (hs : X * (pᴴ * p) = X) :
    pᴴ * (p * X * pᴴ) * p = X := by
  have hs' : (pᴴ * p) * X = X := by
    have := congrArg conjTranspose hs
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX] at this
  calc pᴴ * (p * X * pᴴ) * p = (pᴴ * p) * X * (pᴴ * p) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hs', hs]

/-! ### The coordinate form of Lemma C.2 -/

section Main

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem restr_sum {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (hp : p * pᴴ = 1) (X Y : Matrix n n ℂ) (hXY : X + Y = pᴴ * p) :
    p * X * pᴴ + p * Y * pᴴ = 1 := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, hXY, ← Matrix.mul_assoc, hp, Matrix.one_mul, hp]

theorem restr_herm {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (p : Matrix m n ℂ) (X : Matrix n n ℂ) (hX : Xᴴ = X) : (p * X * pᴴ)ᴴ = p * X * pᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX, Matrix.mul_assoc]

theorem coord_main (H : CoordHyp At Bt η ϕ) :
    ∃ (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ),
      UA * UAᴴ = 1 ∧ UAᴴ * UA = 1 ∧ UB * UBᴴ = 1 ∧ UBᴴ * UB = 1 ∧
      ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ϕ = (1 / 2 : ℂ) • η ∧
      At 2 3 - At 2 2 = (pairCoord (k := kA) (l := lA) (e4 0))ᴴ * swapBlock UA *
        pairCoord (k := kA) (l := lA) (e4 0) ∧
      At 3 3 - At 3 2 = (pairCoord (k := kA) (l := lA) (e4 2))ᴴ * swapBlock UA *
        pairCoord (k := kA) (l := lA) (e4 2) ∧
      Bt 1 3 - Bt 1 2 = (pairCoord (k := kB) (l := lB) hv)ᴴ * swapBlock UB *
        pairCoord (k := kB) (l := lB) hv ∧
      Bt 2 3 - Bt 2 2 = (pairCoord (k := kB) (l := lB) kv)ᴴ * swapBlock UB *
        pairCoord (k := kB) (l := lB) kv := by
  set pA2 := pairCoord (k := kA) (l := lA) (e4 0) with hpA2
  set pA3 := pairCoord (k := kA) (l := lA) (e4 2) with hpA3
  set pB1 := pairCoord (k := kB) (l := lB) hv with hpB1
  set pB2 := pairCoord (k := kB) (l := lB) kv with hpB2
  have uA2 : pA2 * pA2ᴴ = 1 := pairCoord_mul_conj _ unit_e40
  have uA3 : pA3 * pA3ᴴ = 1 := pairCoord_mul_conj _ unit_e42
  have uB1 : pB1 * pB1ᴴ = 1 := pairCoord_mul_conj _ unit_hv
  have uB2 : pB2 * pB2ᴴ = 1 := pairCoord_mul_conj _ unit_kv
  have PA2 : pA2ᴴ * pA2 = coordProj 0 + coordProj 4 := PiA2
  have PA3 : pA3ᴴ * pA3 = coordProj 2 + coordProj 4 := PiA3
  have PB1 : pB1ᴴ * pB1 = blockOf HH := PiB1
  have PB2 : pB2ᴴ * pB2 = blockOf KK := PiB2
  obtain ⟨s22, s23, sum2⟩ := pairA2 H
  obtain ⟨s32, s33, sum3⟩ := pairA3 H
  obtain ⟨t12, t13, sumB1⟩ := pairB1 H
  obtain ⟨t22, t23, sumB2⟩ := pairB2 H
  rw [← PA2] at s22 s23 sum2
  rw [← PA3] at s32 s33 sum3
  rw [← PB1] at t12 t13 sumB1
  rw [← PB2] at t22 t23 sumB2
  -- restricted effects
  set E22 := pA2 * At 2 2 * pA2ᴴ
  set E23 := pA2 * At 2 3 * pA2ᴴ
  set E32 := pA3 * At 3 2 * pA3ᴴ
  set E33 := pA3 * At 3 3 * pA3ᴴ
  set F12 := pB1 * Bt 1 2 * pB1ᴴ
  set F13 := pB1 * Bt 1 3 * pB1ᴴ
  set F22 := pB2 * Bt 2 2 * pB2ᴴ
  set F23 := pB2 * Bt 2 3 * pB2ᴴ
  have hE2 : E23 + E22 = 1 := restr_sum pA2 uA2 _ _ (by rw [add_comm]; exact sum2)
  have hE3 : E33 + E32 = 1 := restr_sum pA3 uA3 _ _ (by rw [add_comm]; exact sum3)
  have hF1 : F13 + F12 = 1 := restr_sum pB1 uB1 _ _ (by rw [add_comm]; exact sumB1)
  have hF2 : F23 + F22 = 1 := restr_sum pB2 uB2 _ _ (by rw [add_comm]; exact sumB2)
  have hF2' : F22 + F23 = 1 := restr_sum pB2 uB2 _ _ sumB2
  -- conditional vectors
  have z21 : ((pA2 ⊗ₖ pB1) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c21]
  have z31 : ((pA3 ⊗ₖ pB1) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c31]
  have z22 : ((pA2 ⊗ₖ pB2) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (1 / 2) η ϕ := by
    rw [pcz, c22]
  have z32 : ((pA3 ⊗ₖ pB2) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ = zvec (-1 / 2) η ϕ := by
    rw [pcz, c32]
  -- zero conditions on the conditional vectors
  have Z : ∀ (x : Fin 4) (y : Fin 3) (a b : Fin 5) {A' B' : Type} [Fintype A'] [DecidableEq A']
      [Fintype B'] [DecidableEq B'] (pa : Matrix A' (XS kA lA) ℂ) (pb : Matrix B' (XS kB lB) ℂ),
      At x a * (paᴴ * pa) = At x a → Bt y b * (pbᴴ * pb) = Bt y b → rawZ x y a b = 0 →
      (jointOp (pa * At x a * paᴴ) (pb * Bt y b * pbᴴ) : Matrix ((A' × B') × ιE) _ ℂ) *ᵥ
        (((pa ⊗ₖ pb) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ) = 0 := by
    intro x y a b A' B' _ _ _ _ pa pb ha hb hr
    rw [restrict_zero pa pb _ _ ha hb, H.zero x y a b (lose hr), mulVec_zero]
  have b21 := binary (zvec (-1 / 2) η ϕ) E23 E22 F13 F12 hE2 hF1
    (by rw [← z21]; exact Z 2 1 3 2 pA2 pB1 s23 t12 (by decide))
    (by rw [← z21]; exact Z 2 1 2 3 pA2 pB1 s22 t13 (by decide))
  have b31 := binary (zvec (-1 / 2) η ϕ) E33 E32 F13 F12 hE3 hF1
    (by rw [← z31]; exact Z 3 1 3 2 pA3 pB1 s33 t12 (by decide))
    (by rw [← z31]; exact Z 3 1 2 3 pA3 pB1 s32 t13 (by decide))
  have b22 := binary (zvec (1 / 2) η ϕ) E23 E22 F22 F23 hE2 hF2'
    (by rw [← z22]; exact Z 2 2 3 3 pA2 pB2 s23 t23 (by decide))
    (by rw [← z22]; exact Z 2 2 2 2 pA2 pB2 s22 t22 (by decide))
  have b32 := binary (zvec (-1 / 2) η ϕ) E33 E32 F23 F22 hE3 hF2
    (by rw [← z32]; exact Z 3 2 3 2 pA3 pB2 s33 t22 (by decide))
    (by rw [← z32]; exact Z 3 2 2 3 pA3 pB2 s32 t23 (by decide))
  have hm : (-1 / 2 : ℂ) ≠ 0 := by norm_num
  have hp : (1 / 2 : ℂ) ≠ 0 := by norm_num
  set R := E23 - E22 with hR
  set R' := E33 - E32 with hR'
  set C := F13 - F12 with hC
  set D := F23 - F22 with hD
  have hRR' : R = R' := by
    have := zfaithA H (-1 / 2) hm (R - R') (by rw [aliceOp_sub, sub_mulVec, b21.1, b31.1, sub_self])
    exact sub_eq_zero.mp this
  have hCD : C = D := by
    have := zfaithB H (-1 / 2) hm (C - D) (by rw [bobOp_sub, sub_mulVec, ← b31.1, b32.1, sub_self])
    exact sub_eq_zero.mp this
  -- reflections
  have hRsq : R * R = 1 := refl_of_proj _ _ hE2 (zfaithA H (-1 / 2) hm _ b21.2.1)
  have hCsq : C * C = 1 := refl_of_proj _ _ hF1 (zfaithB H (-1 / 2) hm _ b21.2.2)
  have hRH : Rᴴ = R := by
    rw [hR, conjTranspose_sub, restr_herm _ _ (H.herA 2 3), restr_herm _ _ (H.herA 2 2)]
  have hCH : Cᴴ = C := by
    rw [hC, conjTranspose_sub, restr_herm _ _ (H.herB 1 3), restr_herm _ _ (H.herB 1 2)]
  -- anticommutation with J
  have hb22 : (aliceOp R : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ = -((bobOp C : Matrix (((Fin kA ⊕ Fin lA) × (Fin kB ⊕ Fin lB)) × ιE) _ ℂ) *ᵥ
      zvec (1 / 2) η ϕ) := by
    rw [b22.1, bobOp_sub, sub_mulVec, ← neg_sub, ← sub_mulVec, ← bobOp_sub, ← hD, ← hCD]
  have hJA : R * Jm kA lA + Jm kA lA * R = 0 := by
    apply zfaithA H (1 / 2) hp
    rw [aliceOp_add, add_mulVec, aliceOp_mul, aliceOp_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      JA_zvec, b21.1, hb22, ← JA_zvec η ϕ, mulVec_mulVec, bobOp_aliceOp, ← aliceOp_bobOp,
      ← mulVec_mulVec, mulVec_neg, add_neg_cancel]
  have hJB : C * Jm kB lB + Jm kB lB * C = 0 := by
    apply zfaithB H (1 / 2) hp
    rw [bobOp_add, add_mulVec, bobOp_mul, bobOp_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      JB_zvec, ← b21.1, ← JB_zvec η ϕ, mulVec_mulVec, aliceOp_bobOp, ← bobOp_aliceOp,
      ← mulVec_mulVec, hb22, mulVec_neg, neg_add_cancel]
  obtain ⟨UA, hUA1, hUA2, hRU⟩ := block_form R hJA hRH hRsq
  obtain ⟨UB, hUB1, hUB2, hCU⟩ := block_form C hJB hCH hCsq
  -- the amplitude relation (4.7)
  have h47 : ∀ (κ : Fin kA) (l' : Fin lB) (e : ιE),
      ∑ l, UA κ l * ϕ ((l, l'), e) = ∑ κ', star (UB κ' l') * ((-1 / 2) * η ((κ, κ'), e)) := by
    intro κ l' e
    have := congrFun b21.1 ((Sum.inl κ, Sum.inr l'), e)
    rw [aliceOp_apply, bobOp_apply, hRU, hCU] at this
    simpa [swapBlock, Fintype.sum_sum_type, zvec, conjTranspose_apply] using this
  have hUB1' : ∀ a b : Fin kB, ∑ l', UB a l' * star (UB b l') = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hUB1 a) b
    simpa [mul_apply, conjTranspose_apply, one_apply] using this
  refine ⟨UA, UB, hUA1, hUA2, hUB1, hUB2, ?_, ?_, ?_, ?_, ?_⟩
  · funext ⟨⟨κ, κ''⟩, e⟩
    rw [kron3_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ l, ∑ l', UA κ l * (-UB) κ'' l' * ϕ ((l, l'), e)
        = ∑ l', (-UB κ'' l') * ∑ l, UA κ l * ϕ ((l, l'), e) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l' _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _
          simp only [Matrix.neg_apply]; ring
      _ = ∑ l', (-UB κ'' l') * ∑ κ', star (UB κ' l') * ((-1 / 2) * η ((κ, κ'), e)) := by
          simp_rw [h47]
      _ = (1 / 2) * ∑ κ', (∑ l', UB κ'' l' * star (UB κ' l')) * η ((κ, κ'), e) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro κ' _
          try rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l' _
          ring
      _ = (1 / 2) * η ((κ, κ''), e) := by
          simp_rw [hUB1', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · have hsupp : (At 2 3 - At 2 2) * (pA2ᴴ * pA2) = At 2 3 - At 2 2 := by
      rw [Matrix.sub_mul, s23, s22]
    have hherm : (At 2 3 - At 2 2)ᴴ = At 2 3 - At 2 2 := by
      rw [conjTranspose_sub, H.herA, H.herA]
    rw [← hRU, hR, show E23 - E22 = pA2 * (At 2 3 - At 2 2) * pA2ᴴ by
      simp only [E23, E22, Matrix.mul_sub, Matrix.sub_mul], unproject pA2 _ hherm hsupp]
  · have hsupp : (At 3 3 - At 3 2) * (pA3ᴴ * pA3) = At 3 3 - At 3 2 := by
      rw [Matrix.sub_mul, s33, s32]
    have hherm : (At 3 3 - At 3 2)ᴴ = At 3 3 - At 3 2 := by
      rw [conjTranspose_sub, H.herA, H.herA]
    rw [← hRU, hRR', hR', show E33 - E32 = pA3 * (At 3 3 - At 3 2) * pA3ᴴ by
      simp only [E33, E32, Matrix.mul_sub, Matrix.sub_mul], unproject pA3 _ hherm hsupp]
  · have hsupp : (Bt 1 3 - Bt 1 2) * (pB1ᴴ * pB1) = Bt 1 3 - Bt 1 2 := by
      rw [Matrix.sub_mul, t13, t12]
    have hherm : (Bt 1 3 - Bt 1 2)ᴴ = Bt 1 3 - Bt 1 2 := by
      rw [conjTranspose_sub, H.herB, H.herB]
    rw [← hCU, hC, show F13 - F12 = pB1 * (Bt 1 3 - Bt 1 2) * pB1ᴴ by
      simp only [F13, F12, Matrix.mul_sub, Matrix.sub_mul], unproject pB1 _ hherm hsupp]
  · have hsupp : (Bt 2 3 - Bt 2 2) * (pB2ᴴ * pB2) = Bt 2 3 - Bt 2 2 := by
      rw [Matrix.sub_mul, t23, t22]
    have hherm : (Bt 2 3 - Bt 2 2)ᴴ = Bt 2 3 - Bt 2 2 := by
      rw [conjTranspose_sub, H.herB, H.herB]
    rw [← hCU, hCD, hD, show F23 - F22 = pB2 * (Bt 2 3 - Bt 2 2) * pB2ᴴ by
      simp only [F23, F22, Matrix.mul_sub, Matrix.sub_mul], unproject pB2 _ hherm hsupp]

end Main

/-! ### Part I: from the strategy to the coordinate hypotheses -/

section PartI

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem sum4_perm {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun c _ => Finset.sum_comm)]

theorem sum3_perm {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]

/-- Diagonal of `Z ρ_A Z†` as a sum of squares of `(Z ⊗ I ⊗ I) Ω`. -/
theorem diag_A (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ) (a : ιA) :
    (Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) * Zᴴ) a a =
      ∑ b, ∑ e, ((aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e) *
        star (((aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e)) := by
  simp only [aliceOp_apply, reducedA, WildeQIT.partialTraceRight, mul_apply, of_apply,
    vecMulVec_apply, Pi.star_apply, conjTranspose_apply, star_sum, star_mul', Finset.mul_sum,
    Finset.sum_mul]
  rw [sum4_perm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a'' _
  apply Finset.sum_congr rfl; intro a' _
  ring

theorem diag_B (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ) (b : ιB) :
    (Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) * Zᴴ) b b =
      ∑ a, ∑ e, ((bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e) *
        star (((bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω) ((a, b), e)) := by
  simp only [bobOp_apply, reducedB, WildeQIT.partialTraceLeft, WildeQIT.partialTraceRight,
    mul_apply, of_apply, vecMulVec_apply, Pi.star_apply, conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [sum4_perm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b'' _
  apply Finset.sum_congr rfl; intro b' _
  ring

theorem sum_sq_zero {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℂ)
    (h : ∑ x, ∑ y, f x y * star (f x y) = 0) : ∀ x y, f x y = 0 := by
  have hre : ∑ x, ∑ y, ‖f x y‖ ^ 2 = 0 := by
    have : ((∑ x, ∑ y, ‖f x y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h]; push_cast
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [Complex.star_def, Complex.mul_conj']
    exact_mod_cast this
  intro x y
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    Finset.sum_nonneg (fun y _ => by positivity))).mp hre x (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).mp h1 y (Finset.mem_univ _)
  simpa using h2

theorem aliceOp_zero_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ)
    (hZ : Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0) :
    (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  funext ⟨⟨a, b⟩, e⟩
  have h := diag_A Ω Z a
  rw [hZ, Matrix.zero_mul, Matrix.zero_apply] at h
  exact sum_sq_zero _ h.symm b e

theorem bobOp_zero_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ)
    (hZ : Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0) :
    (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  funext ⟨⟨a, b⟩, e⟩
  have h := diag_B Ω Z b
  rw [hZ, Matrix.zero_mul, Matrix.zero_apply] at h
  exact sum_sq_zero _ h.symm a e

theorem mul_reducedA_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιA ιA ℂ)
    (h : (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) :
    Z * reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0 := by
  ext a a''
  simp only [reducedA, WildeQIT.partialTraceRight, mul_apply, of_apply, vecMulVec_apply,
    Pi.star_apply, Matrix.zero_apply, Finset.mul_sum]
  rw [sum3_perm]
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro e _
  have := congrFun h ((a, b), e)
  rw [aliceOp_apply] at this
  calc ∑ a', Z a a' * (Ω ((a', b), e) * star (Ω ((a'', b), e)))
      = (∑ a', Z a a' * Ω ((a', b), e)) * star (Ω ((a'', b), e)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a' _; ring
    _ = 0 := by rw [this]; simp

theorem mul_reducedB_of (Ω : (ιA × ιB) × ιE → ℂ) (Z : Matrix ιB ιB ℂ)
    (h : (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) :
    Z * reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))) = 0 := by
  ext b b''
  simp only [reducedB, WildeQIT.partialTraceLeft, WildeQIT.partialTraceRight, mul_apply, of_apply,
    vecMulVec_apply, Pi.star_apply, Matrix.zero_apply, Finset.mul_sum]
  rw [sum3_perm]
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro e _
  have := congrFun h ((a, b), e)
  rw [bobOp_apply] at this
  calc ∑ b', Z b b' * (Ω ((a, b'), e) * star (Ω ((a, b''), e)))
      = (∑ b', Z b b' * Ω ((a, b'), e)) * star (Ω ((a, b''), e)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b' _; ring
    _ = 0 := by rw [this]; simp

end PartI

/-! ### Supports, faithfulness and perfect play -/

theorem trace_partial {P ιE : Type} [Fintype P] [DecidableEq P] [Fintype ιE] [DecidableEq ιE]
    (Ω : P × ιE → ℂ) (X : Matrix P P ℂ) :
    Matrix.trace (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)) * X) =
      star Ω ⬝ᵥ ((X ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω) := by
  unfold WildeQIT.partialTraceRight
  simp only [Matrix.trace, Matrix.diag, mul_apply, of_apply, vecMulVec_apply, dotProduct,
    mulVec, kroneckerMap_apply, one_apply, Pi.star_apply, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro p' _
  ring


theorem mat_ext_mulVec {m n : Type} [Fintype n] [DecidableEq n] (M N : Matrix m n ℂ)
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem supp_mul {n : Type} [Fintype n] [DecidableEq n] (s ρ : Matrix n n ℂ) (hs : IsSupportProj s ρ) :
    s * ρ = ρ := by
  apply mat_ext_mulVec
  intro v
  have hv : ρ *ᵥ v ∈ LinearMap.range s.mulVecLin := by
    rw [hs.2.2]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  rw [mulVecLin_apply] at hu
  rw [← mulVec_mulVec, ← hu, mulVec_mulVec, hs.2.1]

theorem mul_supp_zero {n : Type} [Fintype n] [DecidableEq n] (s ρ Z : Matrix n n ℂ)
    (hs : IsSupportProj s ρ) (hZ : Z * ρ = 0) : Z * s = 0 := by
  apply mat_ext_mulVec
  intro v
  have hv : s *ᵥ v ∈ LinearMap.range ρ.mulVecLin := by
    rw [← hs.2.2]; exact ⟨v, rfl⟩
  obtain ⟨u, hu⟩ := hv
  rw [mulVecLin_apply] at hu
  rw [← mulVec_mulVec, ← hu, mulVec_mulVec, hZ, zero_mulVec, zero_mulVec]

section Supp

variable {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιE] [DecidableEq ιE]

theorem aliceOp_supp (Ω : (ιA × ιB) × ιE → ℂ) (sA : Matrix ιA ιA ℂ)
    (hs : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))))) :
    (aliceOp sA : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = Ω := by
  have h := aliceOp_zero_of Ω (1 - sA) (by rw [Matrix.sub_mul, Matrix.one_mul, supp_mul _ _ hs, sub_self])
  rw [aliceOp_sub, aliceOp_one, sub_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

theorem bobOp_supp (Ω : (ιA × ιB) × ιE → ℂ) (sB : Matrix ιB ιB ℂ)
    (hs : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))))) :
    (bobOp sB : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = Ω := by
  have h := bobOp_zero_of Ω (1 - sB) (by rw [Matrix.sub_mul, Matrix.one_mul, supp_mul _ _ hs, sub_self])
  rw [bobOp_sub, bobOp_one, sub_mulVec, one_mulVec, sub_eq_zero] at h
  exact h.symm

theorem faithful_A (Ω : (ιA × ιB) × ιE → ℂ) (sA : Matrix ιA ιA ℂ)
    (hs : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    (Z : Matrix ιA ιA ℂ) (h : (aliceOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) : Z * sA = 0 :=
  mul_supp_zero _ _ _ hs (mul_reducedA_of Ω Z h)

theorem faithful_B (Ω : (ιA × ιB) × ιE → ℂ) (sB : Matrix ιB ιB ℂ)
    (hs : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    (Z : Matrix ιB ιB ℂ) (h : (bobOp Z : Matrix ((ιA × ιB) × ιE) _ ℂ) *ᵥ Ω = 0) : Z * sB = 0 :=
  mul_supp_zero _ _ _ hs (mul_reducedB_of Ω Z h)

end Supp

theorem pred_iff_win' (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    G5.predicate x y a b = true ↔ win x y a b := by
  simp [G5]

theorem lost_zero (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    (x : Fin 4) (y : Fin 3) (a b : Fin 5) (hl : ¬ win x y a b) :
    S.outcomeProbability x y a b = 0 := by
  have hnn : ∀ x y a b, 0 ≤ S.outcomeProbability x y a b := S.outcomeProbability_nonneg
  set L : Fin 4 → Fin 3 → ℝ := fun x y => ∑ a, ∑ b,
    if G5.predicate x y a b = true then 0 else S.outcomeProbability x y a b
  have hL : ∀ x y, 0 ≤ L x y := fun x y =>
    Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by split_ifs; exacts [le_rfl, hnn _ _ _ _]))
  have hsplit : ∀ x y, L x y = 1 - ∑ a, ∑ b,
      if G5.predicate x y a b = true then S.outcomeProbability x y a b else 0 := by
    intro x y
    rw [← S.outcomeProbability_normalized x y, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _
    split_ifs <;> ring
  have htot : ∑ x, ∑ y, G5.questionWeight x y * L x y = 0 := by
    have h1 : ∑ x, ∑ y, G5.questionWeight x y * L x y =
        (∑ x, ∑ y, G5.questionWeight x y) - S.winProbability := by
      unfold SelfTestG5.QPR.Strategy.winProbability
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      rw [hsplit]; ring
    rw [h1, G5.weight_normalized, hS, sub_self]
  have hw : ∀ x y, G5.questionWeight x y = 1 / 12 := fun _ _ => rfl
  have hxy : L x y = 0 := by
    have hterm : ∀ x y, 0 ≤ G5.questionWeight x y * L x y := fun x y =>
      mul_nonneg (G5.weight_nonneg x y) (hL x y)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg (fun y _ => hterm x y))).mp htot x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm x y)).mp h1 y (Finset.mem_univ _)
    rw [hw] at h2
    linarith [hL x y]
  have hnp : ¬ (G5.predicate x y a b = true) := fun h => hl ((pred_iff_win' x y a b).mp h)
  have hab : ∀ a b, 0 ≤ (if G5.predicate x y a b = true then 0 else S.outcomeProbability x y a b) :=
    fun a b => by split_ifs; exacts [le_rfl, hnn _ _ _ _]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
    Finset.sum_nonneg (fun b _ => hab a b))).mp hxy a (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hab a b)).mp h1 b (Finset.mem_univ _)
  simpa [hnp] using h2

open scoped ComplexOrder in
theorem perfect_zero (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω)
    (x : Fin 4) (y : Fin 3) (a b : Fin 5) (hl : ¬ win x y a b) :
    (jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) :
      Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  have hP := lost_zero S hS x y a b hl
  unfold SelfTestG5.QPR.Strategy.outcomeProbability SelfTestG5.QPR.Strategy.jointEffect at hP
  rw [← hΩ, trace_partial] at hP
  have hpsd : (jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) :
      Matrix ((S.Alice × S.Bob) × ιE) _ ℂ).PosSemidef :=
    (((S.aliceMeasurement x).positive a).kronecker ((S.bobMeasurement y).positive b)).kronecker
      PosSemidef.one
  have hnn := hpsd.dotProduct_mulVec_nonneg Ω
  apply (hpsd.dotProduct_mulVec_zero_iff Ω).mp
  apply Complex.ext
  · exact hP
  · exact ((Complex.nonneg_iff.mp hnn).2).symm

theorem jointOp_mul {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] (X1 X2 : Matrix ιA ιA ℂ) (Y1 Y2 : Matrix ιB ιB ℂ) :
    (jointOp (X1 * X2) (Y1 * Y2) : Matrix ((ιA × ιB) × ιE) _ ℂ) = jointOp X1 Y1 * jointOp X2 Y2 := by
  unfold jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]

theorem conj_kron {ιA ιB ιE κA κB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (CA : Matrix κA ιA ℂ) (CB : Matrix κB ιB ℂ) (X : Matrix κA κA ℂ) (sB : Matrix ιB ιB ℂ)
    (hB : CBᴴ * CB = sB) :
    ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) * (aliceOp X : Matrix ((κA × κB) × ιE) _ ℂ) *
      ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) = aliceOp (CAᴴ * X * CA) * bobOp sB := by
  unfold aliceOp bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hB]

theorem conj_kronB {ιA ιB ιE κA κB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE] [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (CA : Matrix κA ιA ℂ) (CB : Matrix κB ιB ℂ) (Y : Matrix κB κB ℂ) (sA : Matrix ιA ιA ℂ)
    (hA : CAᴴ * CA = sA) :
    ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) * (bobOp Y : Matrix ((κA × κB) × ιE) _ ℂ) *
      ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) = bobOp (CBᴴ * Y * CB) * aliceOp sA := by
  unfold aliceOp bobOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul, hA]

end W59C2


namespace W59G

open SelfTestG5 W59C2

theorem mat_ext_mulVec' {m n : Type} [Fintype n] [DecidableEq n] (M N : Matrix m n ℂ)
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem exists_supportProj {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) : ∃ s : Matrix n n ℂ, IsSupportProj s ρ := by
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set d : n → ℂ := RCLike.ofReal ∘ hρ.eigenvalues with hd
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : ρ = U * diagonal d * star U := by
    have := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set ind : n → ℂ := fun i => if d i = 0 then 0 else 1 with hind
  set dinv : n → ℂ := fun i => (d i)⁻¹ with hdinv
  have hdreal : ∀ i, star (d i) = d i := by
    intro i; simp [hd, Function.comp]
  have h1 : diagonal ind * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; simp only [hind]; split_ifs with h <;> simp [h]
  have h2 : diagonal d * diagonal dinv = diagonal ind := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; simp only [hind, hdinv]
    split_ifs with h
    · simp [h]
    · exact mul_inv_cancel₀ h
  have h3 : diagonal ind * diagonal ind = diagonal ind := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; simp only [hind]; split_ifs <;> simp
  have hindH : (diagonal ind)ᴴ = diagonal ind := by
    rw [diagonal_conjTranspose]; congr 1; funext i; simp only [hind, Pi.star_apply]
    split_ifs <;> simp
  refine ⟨U * diagonal ind * star U, ?_, ?_, ?_⟩
  · show (U * diagonal ind * star U)ᴴ = U * diagonal ind * star U
    rw [conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      hindH, Matrix.mul_assoc]
  · calc U * diagonal ind * star U * (U * diagonal ind * star U)
        = U * diagonal ind * (star U * U) * diagonal ind * star U := by simp only [Matrix.mul_assoc]
      _ = U * diagonal ind * star U := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc U, h3]
  · apply le_antisymm
    · rintro x ⟨v, rfl⟩
      refine ⟨(U * diagonal dinv * star U) *ᵥ v, ?_⟩
      simp only [mulVecLin_apply]
      rw [mulVec_mulVec, hspec]
      congr 1
      calc U * diagonal d * star U * (U * diagonal dinv * star U)
          = U * (diagonal d * (star U * U) * diagonal dinv) * star U := by simp only [Matrix.mul_assoc]
        _ = U * diagonal ind * star U := by rw [hU1, Matrix.mul_one, h2]
    · rintro x ⟨v, rfl⟩
      refine ⟨ρ *ᵥ v, ?_⟩
      simp only [mulVecLin_apply]
      rw [mulVec_mulVec]
      congr 1
      rw [hspec]
      calc U * diagonal ind * star U * (U * diagonal d * star U)
          = U * (diagonal ind * (star U * U) * diagonal d) * star U := by simp only [Matrix.mul_assoc]
        _ = U * diagonal d * star U := by rw [hU1, Matrix.mul_one, h1]

/-! ### Two purifications see the same linear constraints -/

theorem sum3_perm' {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun b _ => Finset.sum_comm)]

theorem quad_eq {P E : Type} [Fintype P] [Fintype E] (Ω : P × E → ℂ) (f : P → ℂ) :
    ∑ e, (∑ p, f p * Ω (p, e)) * star (∑ p, f p * Ω (p, e)) =
      ∑ p, ∑ p', f p * star (f p') * WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)) p p' := by
  calc ∑ e, (∑ p, f p * Ω (p, e)) * star (∑ p, f p * Ω (p, e))
      = ∑ e, ∑ p, ∑ p', f p * star (f p') * (Ω (p, e) * star (Ω (p', e))) := by
        apply Finset.sum_congr rfl; intro e _
        rw [star_sum, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro p' _
        rw [star_mul']; ring
    _ = ∑ p, ∑ p', ∑ e, f p * star (f p') * (Ω (p, e) * star (Ω (p', e))) := sum3_perm' _
    _ = _ := by
        simp only [WildeQIT.partialTraceRight, of_apply, vecMulVec_apply, Pi.star_apply,
          Finset.mul_sum]

theorem transfer {P E1 E2 : Type} [Fintype P] [Fintype E1] [Fintype E2]
    (Ω1 : P × E1 → ℂ) (Ω2 : P × E2 → ℂ)
    (h : WildeQIT.partialTraceRight (vecMulVec Ω1 (star Ω1)) =
      WildeQIT.partialTraceRight (vecMulVec Ω2 (star Ω2)))
    (f : P → ℂ) (h1 : ∀ e, ∑ p, f p * Ω1 (p, e) = 0) : ∀ e, ∑ p, f p * Ω2 (p, e) = 0 := by
  have h0 : ∑ e, (∑ p, f p * Ω2 (p, e)) * star (∑ p, f p * Ω2 (p, e)) = 0 := by
    rw [quad_eq, ← h, ← quad_eq]
    simp [h1]
  intro e
  have hre : ∑ e, ‖∑ p, f p * Ω2 (p, e)‖ ^ 2 = 0 := by
    have : ((∑ e, ‖∑ p, f p * Ω2 (p, e)‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← h0]; push_cast
      apply Finset.sum_congr rfl; intro e _
      rw [Complex.star_def, Complex.mul_conj']
    exact_mod_cast this
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => by positivity)).mp hre e (Finset.mem_univ _)
  simpa using this

theorem ptr_local {P Q E : Type} [Fintype P] [Fintype Q] [Fintype E] [DecidableEq E]
    (C : Matrix Q P ℂ) (Ω : P × E → ℂ) :
    WildeQIT.partialTraceRight (vecMulVec ((C ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ Ω)
      (star ((C ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ Ω))) =
      C * WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)) * Cᴴ := by
  ext q q'
  simp only [WildeQIT.partialTraceRight, of_apply, vecMulVec_apply, Pi.star_apply, mul_apply,
    conjTranspose_apply, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Finset.sum_ite_eq']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p' _
  apply Finset.sum_congr rfl; intro e _
  ring

/-! ### Support preservation (C.14) -/

open scoped ComplexOrder in
theorem psd_neg_zero {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (h1 : A.PosSemidef)
    (h2 : (-A).PosSemidef) : A = 0 := by
  apply mat_ext_mulVec'
  intro v
  rw [zero_mulVec]
  apply (h1.dotProduct_mulVec_zero_iff v).mp
  have a := h1.dotProduct_mulVec_nonneg v
  have b := h2.dotProduct_mulVec_nonneg v
  rw [neg_mulVec, dotProduct_neg] at b
  exact le_antisymm (neg_nonneg.mp b) a

open scoped ComplexOrder in
/-- `E − E² ≥ 0` for `0 ≤ E ≤ I`. -/
theorem sub_sq_psd {n : Type} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ) (hE : E.PosSemidef)
    (hE1 : (1 - E).PosSemidef) : (E - E * E).PosSemidef := by
  have hH : Eᴴ = E := hE.1
  have hH1 : (1 - E)ᴴ = 1 - E := hE1.1
  have h := (hE.conjTranspose_mul_mul_same (1 - E)).add (hE1.conjTranspose_mul_mul_same E)
  rw [hH1, hH] at h
  have e : (1 - E) * E * (1 - E) + E * (1 - E) * E = E - E * E := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  rwa [e] at h

open scoped ComplexOrder in
/-- (C.14): if `sEs` is a projection on the support then `E` preserves the support. -/
theorem supp_preserve {n : Type} [Fintype n] [DecidableEq n] (E s : Matrix n n ℂ)
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) (hs : sᴴ = s) (hss : s * s = s)
    (hP : (s * E * s) * (s * E * s) = s * E * s) : (1 - s) * E * s = 0 := by
  have hEH : Eᴴ = E := hE.1
  set Y := (1 - s) * E * s with hY
  have hYY : Yᴴ * Y = -(sᴴ * (E - E * E) * s) := by
    have h1s : (1 - s) * (1 - s) = 1 - s := by
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hss]; abel
    have hsEs : s * E * s * E * s = s * E * s := by
      calc s * E * s * E * s = (s * E * s) * (s * E * s) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc s s, hss]
        _ = s * E * s := hP
    have hYH : Yᴴ = s * E * (1 - s) := by
      rw [hY, conjTranspose_mul, conjTranspose_mul, hs, hEH, conjTranspose_sub, conjTranspose_one,
        hs, Matrix.mul_assoc]
    rw [hYH, hY, hs]
    calc s * E * (1 - s) * ((1 - s) * E * s) = s * E * ((1 - s) * (1 - s)) * E * s := by
          simp only [Matrix.mul_assoc]
      _ = s * E * E * s - s * E * s * E * s := by
          rw [h1s]; simp only [mul_sub, sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = -(s * (E - E * E) * s) := by
          rw [hsEs]; simp only [mul_sub, sub_mul, Matrix.mul_assoc]; abel
  have hpsd1 : (Yᴴ * Y).PosSemidef := posSemidef_conjTranspose_mul_self Y
  have hpsd2 : (-(Yᴴ * Y)).PosSemidef := by
    rw [hYY, neg_neg]; exact (sub_sq_psd E hE hE1).conjTranspose_mul_mul_same s
  exact conjTranspose_mul_self_eq_zero.mp (psd_neg_zero _ hpsd1 hpsd2)


/-! ### The identification `(ℂ⁴ ⊗ K) ⊕ L → ℂ⁵ ⊗ K` -/

/-- `J (i, κ) = (i, κ)` for `i < 4` and `J l = |4⟩ ⊗ c U l`. -/
def Jmap (k l : ℕ) (c : ℂ) (U : Matrix (Fin k) (Fin l) ℂ) :
    Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ :=
  Matrix.of fun p q => match q with
    | Sum.inl r => if p.1 = r.1.castSucc ∧ p.2 = r.2 then 1 else 0
    | Sum.inr l' => if p.1 = Fin.last 4 then c * U p.2 l' else 0

@[simp] theorem Jmap_inl {k l : ℕ} (c : ℂ) (U : Matrix (Fin k) (Fin l) ℂ) (i5 : Fin 5) (m : Fin k)
    (r : Fin 4 × Fin k) :
    Jmap k l c U (i5, m) (Sum.inl r) = if i5 = r.1.castSucc ∧ m = r.2 then 1 else 0 := rfl

@[simp] theorem Jmap_inr {k l : ℕ} (c : ℂ) (U : Matrix (Fin k) (Fin l) ℂ) (i5 : Fin 5) (m : Fin k)
    (l' : Fin l) : Jmap k l c U (i5, m) (Sum.inr l') = if i5 = Fin.last 4 then c * U m l' else 0 := rfl

theorem last4 : Fin.last 4 = (4 : Fin 5) := rfl

@[simp] theorem ne_cs1 (i : Fin 4) : (Fin.last 4 = i.castSucc) = False :=
  propext ⟨fun h => Fin.castSucc_ne_last i h.symm, False.elim⟩
@[simp] theorem ne_cs2 (i : Fin 4) : (i.castSucc = Fin.last 4) = False :=
  propext ⟨fun h => Fin.castSucc_ne_last i h, False.elim⟩
@[simp] theorem ne_cs3 (i : Fin 4) : ((4 : Fin 5) = i.castSucc) = False := ne_cs1 i
@[simp] theorem ne_cs4 (i : Fin 4) : (i.castSucc = (4 : Fin 5)) = False := ne_cs2 i

@[simp] theorem star_ite01 (p : Prop) [Decidable p] :
    star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem Jmap_isometry {k l : ℕ} (c : ℂ) (hc : star c * c = 1) (U : Matrix (Fin k) (Fin l) ℂ)
    (hU : Uᴴ * U = 1) : (Jmap k l c U)ᴴ * Jmap k l c U = 1 := by
  ext q q'
  simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc]
  rcases q with ⟨i, κ⟩ | l1 <;> rcases q' with ⟨j, κ'⟩ | l2
  · simp only [Jmap_inl, Fin.castSucc_inj, ne_cs1, false_and, if_false, star_ite01,
      Finset.sum_const_zero, add_zero, one_apply, Sum.inl.injEq, Prod.ext_iff, ite_and, mul_ite,
      ite_mul, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases h1 : i = j <;> by_cases h2 : κ = κ' <;> simp [h1, h2, eq_comm]
  · simp [one_apply]
  · simp [one_apply]
  · simp only [Jmap_inr, ne_cs1, if_false, star_zero, zero_mul, Finset.sum_const_zero,
      zero_add, if_true, star_mul', one_apply, Sum.inr.injEq, Fin.castSucc_ne_last]
    have := congrFun (congrFun hU l1) l2
    simp only [mul_apply, conjTranspose_apply, one_apply] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro m _
    linear_combination (star (U m l1) * U m l2) * hc

/-- `(w e₄ᵀ + e₄ wᵀ)` for `w` in the first four coordinates. -/
noncomputable def Ew (w : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j => (if j = Fin.last 4 then ((emb5 w i : ℝ) : ℂ) else 0) +
    (if i = Fin.last 4 then ((emb5 w j : ℝ) : ℂ) else 0)

theorem emb5_castSucc (w : Fin 4 → ℝ) (i : Fin 4) : emb5 w i.castSucc = w i := by
  simp [emb5, Fin.castSucc]

theorem emb5_last (w : Fin 4 → ℝ) : emb5 w (Fin.last 4) = 0 := by
  simp [emb5]

theorem Jblock {k l : ℕ} (c : ℂ) (U : Matrix (Fin k) (Fin l) ℂ) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hX1 : ∀ i : Fin 4, X i.castSucc (Fin.last 4) = 0) (hX2 : ∀ i : Fin 4, X (Fin.last 4) i.castSucc = 0) :
    Jmap k l c U * (blockOf X : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) =
      (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Jmap k l c U := by
  have hX1' : ∀ i : Fin 4, X i.castSucc 4 = 0 := hX1
  have hX2' : ∀ i : Fin 4, X 4 i.castSucc = 0 := hX2
  ext ⟨i5, m⟩ q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]
  rcases q with ⟨i, κ⟩ | l1
  · induction i5 using Fin.lastCases with
    | last =>
      simp [blockOf, last4, hX2', ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq, Fin.castSucc_inj]
    | cast i' =>
      simp only [blockOf, Jmap_inl, Jmap_inr, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
        kroneckerMap_apply, submatrix_apply, one_apply, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, ite_and, Fin.castSucc_inj, ite_mul, mul_ite, one_mul,
        zero_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_ite_irrel, ne_cs2, if_false]
  · induction i5 using Fin.lastCases with
    | last =>
      simp [blockOf, last4, one_apply, Finset.sum_ite_eq', Finset.sum_ite_eq]
      ring
    | cast i' =>
      simp [blockOf, ← last4, hX1']

/-- The swap `P_w† [[0, U], [U†, 0]] P_w` in closed form. -/
def Dsw {k l : ℕ} (w : Fin 4 → ℝ) (U : Matrix (Fin k) (Fin l) ℂ) :
    Matrix ((Fin 4 × Fin k) ⊕ Fin l) ((Fin 4 × Fin k) ⊕ Fin l) ℂ :=
  Matrix.of fun q q' => match q, q' with
    | Sum.inl r, Sum.inr l' => ((w r.1 : ℝ) : ℂ) * U r.2 l'
    | Sum.inr l', Sum.inl r => ((w r.1 : ℝ) : ℂ) * star (U r.2 l')
    | _, _ => 0

theorem Dsw_eq {k l : ℕ} (w : Fin 4 → ℝ) (U : Matrix (Fin k) (Fin l) ℂ) :
    (pairCoord (k := k) (l := l) w)ᴴ * swapBlock U * pairCoord (k := k) (l := l) w = Dsw w U := by
  ext q q'
  simp only [mul_apply, conjTranspose_apply, pc_star]
  rcases q with ⟨i, κ⟩ | l1 <;> rcases q' with ⟨j, κ'⟩ | l2 <;>
    simp [pairCoord, swapBlock, Dsw, Fintype.sum_sum_type, one_apply, conjTranspose_apply,
      Finset.sum_ite_eq', Finset.sum_ite_eq, ite_mul, mul_ite] <;> ring

theorem Jswap {k l : ℕ} (c : ℂ) (hc : c * c = 1) (U : Matrix (Fin k) (Fin l) ℂ) (hU : U * Uᴴ = 1)
    (w : Fin 4 → ℝ) :
    Jmap k l c U * Dsw w U = c • ((Ew w ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Jmap k l c U) := by
  have hU' : ∀ a b : Fin k, ∑ l', U a l' * star (U b l') = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hU a) b
    simpa [mul_apply, conjTranspose_apply, one_apply] using this
  ext ⟨i5, m⟩ q
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, kroneckerMap_apply, one_apply, smul_eq_mul]
  rcases q with ⟨i, κ⟩ | l1
  · induction i5 using Fin.lastCases with
    | last =>
      simp [Dsw, Ew, emb5_castSucc, emb5_last, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
      calc ∑ a, c * U m a * (((w i : ℝ) : ℂ) * (starRingEnd ℂ) (U κ a))
          = c * ((w i : ℝ) : ℂ) * ∑ a, U m a * star (U κ a) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
            rw [Complex.star_def]; ring
        _ = if m = κ then c * ((w i : ℝ) : ℂ) else 0 := by
            rw [hU' m κ]; split_ifs <;> simp
    | cast i' =>
      simp [Dsw, Ew, emb5_castSucc, emb5_last, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
  · induction i5 using Fin.lastCases with
    | last =>
      simp [Dsw, Ew, emb5_castSucc, emb5_last, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
      right; left; exact emb5_last w
    | cast i' =>
      simp [Dsw, Ew, emb5_castSucc, emb5_last, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]
      linear_combination (-(((w i' : ℝ) : ℂ) * U m l1)) * hc

/-! ### Numerical facts about `A⋆`, `B⋆` -/

/-- `B⋆_yb` as an eighth of an integer matrix. -/
def BIm (y : Fin 3) (b : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => bZ y b i * bZ y b j * mBZ y b

theorem mBZ_mul' : ∀ y b, mBZ y b * nBZ y b = 8 := by decide

theorem cB_sq' (y : Fin 3) (b : Fin 5) : cB y b * cB y b = (mBZ y b : ℝ) / 8 := by
  have h := mBZ_mul' y b
  have hn : (0 : ℝ) ≤ (nBZ y b : ℝ) / 4 := by
    have : (0 : ℤ) ≤ nBZ y b := Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    have : (0 : ℝ) ≤ nBZ y b := by exact_mod_cast this
    positivity
  have hr : (mBZ y b : ℝ) * nBZ y b = 8 := by exact_mod_cast h
  have hne : (nBZ y b : ℝ) ≠ 0 := by intro h0; rw [h0] at hr; simp at hr
  unfold cB
  have e : (Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2 * ((Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 2) =
      (Real.sqrt ((nBZ y b : ℝ) / 4) * Real.sqrt ((nBZ y b : ℝ) / 4))⁻¹ / 4 := by
    rw [mul_inv]; ring
  rw [e, Real.mul_self_sqrt hn]
  field_simp
  linarith

theorem Bstar_int (y : Fin 3) (b : Fin 5) :
    Bstar y b = (1 / 8 : ℂ) • (BIm y b).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Bstar, map_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, BIm, of_apply]
  rw [v_eq]
  have h := cB_sq' y b
  have : cB y b * (bZ y b i : ℝ) * (cB y b * bZ y b j) = (mBZ y b : ℝ) / 8 * (bZ y b i * bZ y b j) := by
    rw [← h]; ring
  simp only []
  rw [this]
  push_cast
  ring

/-- Block-diagonality of a `5 × 5` matrix. -/
def BlockDiag (X : Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  (∀ i : Fin 4, X i.castSucc (Fin.last 4) = 0) ∧ (∀ i : Fin 4, X (Fin.last 4) i.castSucc = 0)

theorem blockDiag_int (r : ℂ) (Z : Matrix (Fin 5) (Fin 5) ℤ)
    (h1 : ∀ i : Fin 4, Z i.castSucc (Fin.last 4) = 0) (h2 : ∀ i : Fin 4, Z (Fin.last 4) i.castSucc = 0) :
    BlockDiag (r • Z.map (Int.cast : ℤ → ℂ)) :=
  ⟨fun i => by simp only [Matrix.smul_apply, map_apply, h1 i, Int.cast_zero, smul_zero],
   fun i => by simp only [Matrix.smul_apply, map_apply, h2 i, Int.cast_zero, smul_zero]⟩

theorem Astar_bd (x : Fin 4) (a : Fin 5) (h : x.val ≤ 1 ∨ a.val ≤ 1 ∨ a = 4) : BlockDiag (Astar x a) := by
  rw [Astar_int]
  apply blockDiag_int
  · revert h; revert x a; decide
  · revert h; revert x a; decide

theorem Bstar_bd (y : Fin 3) (b : Fin 5) (h : y = 0 ∨ b = 0 ∨ b = 1 ∨ b = 4) : BlockDiag (Bstar y b) := by
  rw [Bstar_int]
  apply blockDiag_int
  · revert h; revert y b; decide
  · revert h; revert y b; decide

theorem numeric_mul' {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi Zi : Matrix (Fin 5) (Fin 5) ℤ) (a b c : ℂ) (r : ℤ)
    (h4 : Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc =
      r • Zi.submatrix Fin.castSucc Fin.castSucc) (h44 : Xi 4 4 * Yi 4 4 = r * Zi 4 4)
    (habc : a * b * r = c) :
    (blockOf (a • Xi.map (Int.cast : ℤ → ℂ)) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (b • Yi.map (Int.cast : ℤ → ℂ)) = blockOf (c • Zi.map (Int.cast : ℤ → ℂ)) := by
  apply blockOf_mul
  · ext i j
    have := congrFun (congrFun h4 i) j
    simp only [mul_apply, submatrix_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
    have hc : ((∑ k, Xi (Fin.castSucc i) (Fin.castSucc k) * Yi (Fin.castSucc k) (Fin.castSucc j) : ℤ) : ℂ)
        = ((r * Zi (Fin.castSucc i) (Fin.castSucc j) : ℤ) : ℂ) := by exact_mod_cast this
    push_cast at hc
    calc ∑ k, a * (Xi (Fin.castSucc i) (Fin.castSucc k) : ℂ) * (b * (Yi (Fin.castSucc k) (Fin.castSucc j) : ℂ))
        = a * b * ∑ k, (Xi (Fin.castSucc i) (Fin.castSucc k) : ℂ) * (Yi (Fin.castSucc k) (Fin.castSucc j) : ℂ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = c * (Zi (Fin.castSucc i) (Fin.castSucc j) : ℂ) := by rw [hc, ← habc]; ring
  · simp only [Matrix.smul_apply, map_apply, smul_eq_mul]
    have hc : ((Xi 4 4 * Yi 4 4 : ℤ) : ℂ) = ((r * Zi 4 4 : ℤ) : ℂ) := by exact_mod_cast h44
    push_cast at hc
    rw [← habc]
    linear_combination a * b * hc

theorem sum2_int (x : Fin 4) (a b : Fin 5) :
    Astar x a + Astar x b = (1 / 2 : ℂ) • (AIm x a + AIm x b).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Astar_int, Matrix.add_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
  push_cast; ring

theorem blockOf_zero' {κ ν : Type} [DecidableEq κ] [DecidableEq ν] :
    (blockOf (0 : Matrix (Fin 5) (Fin 5) ℂ) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = 0 := by
  ext p q; rcases p with ⟨i, a⟩ | l <;> rcases q with ⟨j, b⟩ | l' <;> simp [blockOf]

theorem numeric_mul'' {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi Zi : Matrix (Fin 5) (Fin 5) ℤ) (a b c : ℂ) (r : ℤ)
    (h4 : r • (Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc) =
      Zi.submatrix Fin.castSucc Fin.castSucc) (h44 : r * (Xi 4 4 * Yi 4 4) = Zi 4 4)
    (habc : a * b = c * r) :
    (blockOf (a • Xi.map (Int.cast : ℤ → ℂ)) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (b • Yi.map (Int.cast : ℤ → ℂ)) = blockOf (c • Zi.map (Int.cast : ℤ → ℂ)) := by
  apply blockOf_mul
  · ext i j
    have := congrFun (congrFun h4 i) j
    simp only [mul_apply, submatrix_apply, Matrix.smul_apply, map_apply, smul_eq_mul] at this ⊢
    have hc : ((r * ∑ k, Xi (Fin.castSucc i) (Fin.castSucc k) * Yi (Fin.castSucc k) (Fin.castSucc j) : ℤ) : ℂ)
        = ((Zi (Fin.castSucc i) (Fin.castSucc j) : ℤ) : ℂ) := by exact_mod_cast this
    push_cast at hc
    calc ∑ k, a * (Xi (Fin.castSucc i) (Fin.castSucc k) : ℂ) * (b * (Yi (Fin.castSucc k) (Fin.castSucc j) : ℂ))
        = a * b * ∑ k, (Xi (Fin.castSucc i) (Fin.castSucc k) : ℂ) * (Yi (Fin.castSucc k) (Fin.castSucc j) : ℂ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ = c * (Zi (Fin.castSucc i) (Fin.castSucc j) : ℂ) := by rw [← hc, habc]; ring
  · simp only [Matrix.smul_apply, map_apply, smul_eq_mul]
    have hc : ((r * (Xi 4 4 * Yi 4 4) : ℤ) : ℂ) = ((Zi 4 4 : ℤ) : ℂ) := by exact_mod_cast h44
    push_cast at hc
    rw [← hc]
    linear_combination (↑(Xi 4 4) * ↑(Yi 4 4)) * habc

theorem single_sum {n : Type} [Fintype n] [DecidableEq n] (E : Fin 5 → Matrix n n ℂ) (P : Matrix n n ℂ)
    (s : Fin 5) (hsum : ∑ t, E t = 1) (h1 : E s * P = E s) (h0 : ∀ t, t ≠ s → E t * P = 0) :
    E s = P := by
  have : (∑ t, E t) * P = E s := by
    rw [Finset.sum_mul, Fintype.sum_eq_single s (fun t ht => h0 t ht), h1]
  rw [hsum, Matrix.one_mul] at this
  exact this.symm

section Effects

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem alice_supp1 (H : CoordHyp At Bt η ϕ) (x : Fin 4) (a b : Fin 5)
    (hz : ∀ b', b' ≠ b → rawZ x 0 a b' = 0) : At x a * coordProj b = At x a := by
  conv_rhs => rw [← Matrix.mul_one (At x a), ← sum_coordProj, Finset.mul_sum,
    Fintype.sum_eq_single b (fun b' hb => GA H x a b' (lose (hz b' hb)))]

theorem bob_supp2 (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x.val ≤ 1) (y : Fin 3) (b : Fin 5)
    (a1 a2 : Fin 5) (hd : a1 ≠ a2) (hl : ∀ a, a ≠ a1 → a ≠ a2 → rawZ x y a b = 0) :
    Bt y b * blockOf (Astar x a1 + Astar x a2) = Bt y b := by
  rw [blockOf_add, Matrix.mul_add]
  conv_rhs => rw [bob_expand H x y b]
  rw [Fintype.sum_eq_add a1 a2 hd (fun a ha => GB H x y a b (Or.inl hx) (lose (hl a ha.1 ha.2)))]

theorem alice_four (H : CoordHyp At Bt η ϕ) (x : Fin 4) (hx : x = 2 ∨ x = 3) :
    At x 4 = blockOf (Astar x 4) := by
  rcases hx with rfl | rfl
  · have hA : Astar 2 4 = Matrix.single 3 3 (1 : ℂ) := by
      rw [Astar_int]; ext i j; fin_cases i <;> fin_cases j <;> simp [AIm, aZ, mAZ, Matrix.single_apply]
    rw [hA, ← coordProj_eq]
    apply single_sum (At 2) _ 4 (H.sumA 2) (alice_supp1 H 2 4 3 (by decide))
    intro t ht
    apply GA H 2 t 3 (lose _)
    revert t; decide
  · have hA : Astar 3 4 = Matrix.single 1 1 (1 : ℂ) := by
      rw [Astar_int]; ext i j; fin_cases i <;> fin_cases j <;> simp [AIm, aZ, mAZ, Matrix.single_apply]
    rw [hA, ← coordProj_eq]
    apply single_sum (At 3) _ 4 (H.sumA 3) (alice_supp1 H 3 4 1 (by decide))
    intro t ht
    apply GA H 3 t 1 (lose _)
    revert t; decide

end Effects

section Singles

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem bob_single_gen (E : Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ) (hsum : ∑ t, E t = 1)
    (P : Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ) (PP : Matrix (XS kB lB) (XS kB lB) ℂ)
    (hp2 : E 2 * PP = E 2) (hp3 : E 3 * PP = E 3)
    (hs0 : E 0 * P 0 = E 0) (hs1 : E 1 * P 1 = E 1) (hs4 : E 4 * P 4 = E 4)
    (o01 : P 0 * P 1 = 0) (o04 : P 0 * P 4 = 0) (o10 : P 1 * P 0 = 0) (o14 : P 1 * P 4 = 0)
    (o40 : P 4 * P 0 = 0) (o41 : P 4 * P 1 = 0)
    (q0 : PP * P 0 = 0) (q1 : PP * P 1 = 0) (q4 : PP * P 4 = 0) :
    E 0 = P 0 ∧ E 1 = P 1 ∧ E 4 = P 4 := by
  have key : ∀ b t, (b = 0 ∨ b = 1 ∨ b = 4) → t ≠ b → E t * P b = 0 := by
    intro b t hb ht
    have htt : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by clear ht; revert t; decide
    rcases hb with rfl | rfl | rfl <;> rcases htt with rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl ht
        | (rw [← hs0, Matrix.mul_assoc]; simp [o01, o04])
        | (rw [← hs1, Matrix.mul_assoc]; simp [o10, o14])
        | (rw [← hs4, Matrix.mul_assoc]; simp [o40, o41])
        | (rw [← hp2, Matrix.mul_assoc]; simp [q0, q1, q4])
        | (rw [← hp3, Matrix.mul_assoc]; simp [q0, q1, q4])
  exact ⟨single_sum E _ 0 hsum hs0 (fun t ht => key 0 t (Or.inl rfl) ht),
    single_sum E _ 1 hsum hs1 (fun t ht => key 1 t (Or.inr (Or.inl rfl)) ht),
    single_sum E _ 4 hsum hs4 (fun t ht => key 4 t (Or.inr (Or.inr rfl)) ht)⟩

theorem zero_blockOf_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (Xi Yi : Matrix (Fin 5) (Fin 5) ℤ) (a b : ℂ)
    (h4 : Xi.submatrix Fin.castSucc Fin.castSucc * Yi.submatrix Fin.castSucc Fin.castSucc = 0)
    (h44 : Xi 4 4 * Yi 4 4 = 0) :
    (blockOf (a • Xi.map (Int.cast : ℤ → ℂ)) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) *
      blockOf (b • Yi.map (Int.cast : ℤ → ℂ)) = 0 := by
  rw [numeric_mul'' Xi Yi 0 a b (a * b) 1 (by rw [one_smul, h4]; rfl) (by rw [h44]; rfl) (by ring)]
  rw [show ((a * b) • (0 : Matrix (Fin 5) (Fin 5) ℤ).map (Int.cast : ℤ → ℂ)) = 0 by ext; simp]
  exact blockOf_zero'

theorem HH_int : HH = (1 / 4 : ℂ) • HZ.map (Int.cast : ℤ → ℂ) := rfl
theorem KK_int : KK = (1 / 4 : ℂ) • KZ.map (Int.cast : ℤ → ℂ) := rfl

theorem bob_singles1 (H : CoordHyp At Bt η ϕ) :
    Bt 1 0 = blockOf (Bstar 1 0) ∧ Bt 1 1 = blockOf (Bstar 1 1) ∧ Bt 1 4 = blockOf (Bstar 1 4) := by
  obtain ⟨hp2, hp3, -⟩ := pairB1 H
  have pr : ∀ (a1 a2 a3 a4 b : Fin 5),
      2 • ((AIm 0 a1 + AIm 0 a2).submatrix Fin.castSucc Fin.castSucc *
        (AIm 1 a3 + AIm 1 a4).submatrix Fin.castSucc Fin.castSucc) = (BIm 1 b).submatrix Fin.castSucc Fin.castSucc →
      2 * ((AIm 0 a1 + AIm 0 a2) 4 4 * (AIm 1 a3 + AIm 1 a4) 4 4) = BIm 1 b 4 4 →
      (blockOf (Astar 0 a1 + Astar 0 a2) : Matrix (XS kB lB) (XS kB lB) ℂ) *
        blockOf (Astar 1 a3 + Astar 1 a4) = blockOf (Bstar 1 b) := by
    intro a1 a2 a3 a4 b h4 h44
    rw [sum2_int, sum2_int, Bstar_int]
    exact numeric_mul'' _ _ _ _ _ _ 2 h4 h44 (by norm_num)
  have s0 : Bt 1 0 * blockOf (Bstar 1 0) = Bt 1 0 := by
    rw [← pr 1 2 2 3 0 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 1 0 1 2 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 1 0 2 3 (by decide) (by decide)]
  have s1 : Bt 1 1 * blockOf (Bstar 1 1) = Bt 1 1 := by
    rw [← pr 1 2 1 4 1 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 1 1 1 2 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 1 1 1 4 (by decide) (by decide)]
  have s4 : Bt 1 4 * blockOf (Bstar 1 4) = Bt 1 4 := by
    rw [← pr 0 3 1 4 4 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 1 4 0 3 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 1 4 1 4 (by decide) (by decide)]
  have o : ∀ t b : Fin 5, (BIm 1 t).submatrix Fin.castSucc Fin.castSucc *
      (BIm 1 b).submatrix Fin.castSucc Fin.castSucc = 0 → BIm 1 t 4 4 * BIm 1 b 4 4 = 0 →
      (blockOf (Bstar 1 t) : Matrix (XS kB lB) (XS kB lB) ℂ) * blockOf (Bstar 1 b) = 0 := by
    intro t b h4 h44; rw [Bstar_int, Bstar_int]; exact zero_blockOf_mul _ _ _ _ h4 h44
  have q : ∀ b : Fin 5, HZ.submatrix Fin.castSucc Fin.castSucc *
      (BIm 1 b).submatrix Fin.castSucc Fin.castSucc = 0 → HZ 4 4 * BIm 1 b 4 4 = 0 →
      (blockOf HH : Matrix (XS kB lB) (XS kB lB) ℂ) * blockOf (Bstar 1 b) = 0 := by
    intro b h4 h44; rw [Bstar_int, HH_int]; exact zero_blockOf_mul _ _ _ _ h4 h44
  exact bob_single_gen (Bt 1) (H.sumB 1) (fun b => blockOf (Bstar 1 b)) (blockOf HH) hp2 hp3 s0 s1 s4
    (o 0 1 (by decide) (by decide)) (o 0 4 (by decide) (by decide)) (o 1 0 (by decide) (by decide))
    (o 1 4 (by decide) (by decide)) (o 4 0 (by decide) (by decide)) (o 4 1 (by decide) (by decide))
    (q 0 (by decide) (by decide)) (q 1 (by decide) (by decide)) (q 4 (by decide) (by decide))

theorem bob_singles2 (H : CoordHyp At Bt η ϕ) :
    Bt 2 0 = blockOf (Bstar 2 0) ∧ Bt 2 1 = blockOf (Bstar 2 1) ∧ Bt 2 4 = blockOf (Bstar 2 4) := by
  obtain ⟨hp2, hp3, -⟩ := pairB2 H
  have pr : ∀ (a1 a2 a3 a4 b : Fin 5),
      2 • ((AIm 0 a1 + AIm 0 a2).submatrix Fin.castSucc Fin.castSucc *
        (AIm 1 a3 + AIm 1 a4).submatrix Fin.castSucc Fin.castSucc) = (BIm 2 b).submatrix Fin.castSucc Fin.castSucc →
      2 * ((AIm 0 a1 + AIm 0 a2) 4 4 * (AIm 1 a3 + AIm 1 a4) 4 4) = BIm 2 b 4 4 →
      (blockOf (Astar 0 a1 + Astar 0 a2) : Matrix (XS kB lB) (XS kB lB) ℂ) *
        blockOf (Astar 1 a3 + Astar 1 a4) = blockOf (Bstar 2 b) := by
    intro a1 a2 a3 a4 b h4 h44
    rw [sum2_int, sum2_int, Bstar_int]
    exact numeric_mul'' _ _ _ _ _ _ 2 h4 h44 (by norm_num)
  have s0 : Bt 2 0 * blockOf (Bstar 2 0) = Bt 2 0 := by
    rw [← pr 0 2 2 4 0 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 2 0 0 2 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 2 0 2 4 (by decide) (by decide)]
  have s1 : Bt 2 1 * blockOf (Bstar 2 1) = Bt 2 1 := by
    rw [← pr 1 3 2 4 1 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 2 1 1 3 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 2 1 2 4 (by decide) (by decide)]
  have s4 : Bt 2 4 * blockOf (Bstar 2 4) = Bt 2 4 := by
    rw [← pr 0 2 1 3 4 (by decide) (by decide), ← Matrix.mul_assoc,
      bob_supp2 H 0 (by decide) 2 4 0 2 (by decide) (by decide),
      bob_supp2 H 1 (by decide) 2 4 1 3 (by decide) (by decide)]
  have o : ∀ t b : Fin 5, (BIm 2 t).submatrix Fin.castSucc Fin.castSucc *
      (BIm 2 b).submatrix Fin.castSucc Fin.castSucc = 0 → BIm 2 t 4 4 * BIm 2 b 4 4 = 0 →
      (blockOf (Bstar 2 t) : Matrix (XS kB lB) (XS kB lB) ℂ) * blockOf (Bstar 2 b) = 0 := by
    intro t b h4 h44; rw [Bstar_int, Bstar_int]; exact zero_blockOf_mul _ _ _ _ h4 h44
  have q : ∀ b : Fin 5, KZ.submatrix Fin.castSucc Fin.castSucc *
      (BIm 2 b).submatrix Fin.castSucc Fin.castSucc = 0 → KZ 4 4 * BIm 2 b 4 4 = 0 →
      (blockOf KK : Matrix (XS kB lB) (XS kB lB) ℂ) * blockOf (Bstar 2 b) = 0 := by
    intro b h4 h44; rw [Bstar_int, KK_int]; exact zero_blockOf_mul _ _ _ _ h4 h44
  exact bob_single_gen (Bt 2) (H.sumB 2) (fun b => blockOf (Bstar 2 b)) (blockOf KK) hp2 hp3 s0 s1 s4
    (o 0 1 (by decide) (by decide)) (o 0 4 (by decide) (by decide)) (o 1 0 (by decide) (by decide))
    (o 1 4 (by decide) (by decide)) (o 4 0 (by decide) (by decide)) (o 4 1 (by decide) (by decide))
    (q 0 (by decide) (by decide)) (q 1 (by decide) (by decide)) (q 4 (by decide) (by decide))

end Singles

/-! ### The pair effects in the extracted coordinates -/

theorem emb5_hv : ∀ i : Fin 5, emb5 hv i = (hZ i : ℝ) / 2 := by
  intro i; fin_cases i
  · show hv 0 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show hv 1 = _; show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show hv 2 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show hv 3 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (0 : ℝ) = ((0 : ℤ) : ℝ) / 2; norm_num

theorem emb5_kv : ∀ i : Fin 5, emb5 kv i = (kZ i : ℝ) / 2 := by
  intro i; fin_cases i
  · show kv 0 = _; show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show kv 1 = _; show (1 / 2 : ℝ) = ((1 : ℤ) : ℝ) / 2; norm_num
  · show kv 2 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show kv 3 = _; show (-1 / 2 : ℝ) = ((-1 : ℤ) : ℝ) / 2; norm_num
  · show (0 : ℝ) = ((0 : ℤ) : ℝ) / 2; norm_num

theorem emb5_e4 (k : Fin 4) : ∀ i : Fin 5, emb5 (e4 k) i = if i = k.castSucc then 1 else 0 := by
  intro i
  fin_cases k <;> fin_cases i <;> simp [emb5, e4, Pi.single_apply] <;> decide

theorem num_A23 : Astar 2 3 = (1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 4 4 1 + Ew (e4 0)) ∧
    Astar 2 2 = (1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 4 4 1 - Ew (e4 0)) := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [Astar_int]; ext i j
    simp only [Ew, emb5_e4, Matrix.smul_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, of_apply, smul_eq_mul, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp [last4, AIm, aZ, mAZ] <;> norm_num

theorem num_A33 : Astar 3 3 = (1 / 2 : ℂ) • (Matrix.single 2 2 1 + Matrix.single 4 4 1 + Ew (e4 2)) ∧
    Astar 3 2 = (1 / 2 : ℂ) • (Matrix.single 2 2 1 + Matrix.single 4 4 1 - Ew (e4 2)) := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [Astar_int]; ext i j
    simp only [Ew, emb5_e4, Matrix.smul_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, of_apply, smul_eq_mul, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp [last4, AIm, aZ, mAZ] <;> norm_num

theorem num_B13 : Bstar 1 3 = (1 / 2 : ℂ) • (HH - Ew hv) ∧ Bstar 1 2 = (1 / 2 : ℂ) • (HH + Ew hv) := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [Bstar_int]; ext i j
    simp only [Ew, emb5_hv, HH, Matrix.smul_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [last4, BIm, bZ, mBZ, HZ, hZ] <;> norm_num

theorem num_B23 : Bstar 2 3 = (1 / 2 : ℂ) • (KK - Ew kv) ∧ Bstar 2 2 = (1 / 2 : ℂ) • (KK + Ew kv) := by
  refine ⟨?_, ?_⟩
  all_goals
    rw [Bstar_int]; ext i j
    simp only [Ew, emb5_kv, KK, Matrix.smul_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, of_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [last4, BIm, bZ, mBZ, KZ, kZ] <;> norm_num

theorem kron_one_lin {k : ℕ} (a : ℂ) (X Y : Matrix (Fin 5) (Fin 5) ℂ) :
    (a • (X + Y)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) = a • (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) +
      Y ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  rw [smul_kronecker, add_kronecker]

theorem sub_kron {k : ℕ} (A B : Matrix (Fin 5) (Fin 5) ℂ) :
    (A - B) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) = A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) -
      B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [sub_mul]

theorem J_pair {k l : ℕ} (c : ℂ) (hc : c * c = 1) (U : Matrix (Fin k) (Fin l) ℂ) (hU : U * Uᴴ = 1)
    (w : Fin 4 → ℝ) (P5 : Matrix (Fin 5) (Fin 5) ℂ) (hbd : BlockDiag P5)
    (E2 E3 : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (hsum : E2 + E3 = blockOf P5) (hdiff : E3 - E2 = Dsw w U) :
    Jmap k l c U * E3 = (((1 / 2 : ℂ) • (P5 + c • Ew w)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Jmap k l c U ∧
    Jmap k l c U * E2 = (((1 / 2 : ℂ) • (P5 - c • Ew w)) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * Jmap k l c U := by
  have hE3 : E3 = (1 / 2 : ℂ) • (blockOf P5 + Dsw w U) := by
    rw [← hsum, ← hdiff]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have hE2 : E2 = (1 / 2 : ℂ) • (blockOf P5 - Dsw w U) := by
    rw [← hsum, ← hdiff]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul]; ring
  have hB := Jblock c U P5 hbd.1 hbd.2
  have hS := Jswap c hc U hU w
  constructor
  · rw [hE3, Matrix.mul_smul, Matrix.mul_add, hB, hS, smul_kronecker, add_kronecker, smul_kronecker,
      Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  · rw [hE2, Matrix.mul_smul, Matrix.mul_sub, hB, hS, smul_kronecker, sub_kron, smul_kronecker,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul]

section Intertwine

variable {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {At : Fin 4 → Fin 5 → Matrix (XS kA lA) (XS kA lA) ℂ}
  {Bt : Fin 3 → Fin 5 → Matrix (XS kB lB) (XS kB lB) ℂ}
  {η : (Fin kA × Fin kB) × ιE → ℂ} {ϕ : (Fin lA × Fin lB) × ιE → ℂ}

theorem cP_eq2 (i j : Fin 5) :
    (coordProj i + coordProj j : Matrix (XS kA lA) (XS kA lA) ℂ) =
      blockOf (Matrix.single i i 1 + Matrix.single j j 1) := by
  rw [blockOf_add]; rfl

theorem bd_single2 (i j : Fin 5) (hi : i = 0 ∨ i = 2) :
    BlockDiag (Matrix.single i i (1 : ℂ) + Matrix.single 4 4 1) := by
  rcases hi with rfl | rfl <;> constructor <;> intro t <;> fin_cases t <;>
    simp [Matrix.single_apply, last4]

theorem alice_int (H : CoordHyp At Bt η ϕ) (UA : Matrix (Fin kA) (Fin lA) ℂ) (hUA : UA * UAᴴ = 1)
    (hdA2 : At 2 3 - At 2 2 = Dsw (e4 0) UA) (hdA3 : At 3 3 - At 3 2 = Dsw (e4 2) UA)
    (x : Fin 4) (a : Fin 5) :
    Jmap kA lA 1 UA * At x a = (Astar x a ⊗ₖ (1 : Matrix (Fin kA) (Fin kA) ℂ)) * Jmap kA lA 1 UA := by
  by_cases hk : x.val ≤ 1 ∨ a.val ≤ 1
  · rw [H.knownA x a hk]
    have hbd := Astar_bd x a (by tauto)
    exact Jblock 1 UA _ hbd.1 hbd.2
  · have hx : x = 2 ∨ x = 3 := by revert hk; revert x a; decide
    have ha : a = 2 ∨ a = 3 ∨ a = 4 := by revert hk; revert x a; decide
    rcases ha with rfl | rfl | rfl
    · rcases hx with rfl | rfl
      · have h := (J_pair 1 (by norm_num) UA hUA (e4 0) _ (bd_single2 0 4 (Or.inl rfl)) (At 2 2) (At 2 3)
          (by rw [(pairA2 H).2.2, cP_eq2]) hdA2).2
        rw [h, num_A23.2, one_smul]
      · have h := (J_pair 1 (by norm_num) UA hUA (e4 2) _ (bd_single2 2 4 (Or.inr rfl)) (At 3 2) (At 3 3)
          (by rw [(pairA3 H).2.2, cP_eq2]) hdA3).2
        rw [h, num_A33.2, one_smul]
    · rcases hx with rfl | rfl
      · have h := (J_pair 1 (by norm_num) UA hUA (e4 0) _ (bd_single2 0 4 (Or.inl rfl)) (At 2 2) (At 2 3)
          (by rw [(pairA2 H).2.2, cP_eq2]) hdA2).1
        rw [h, num_A23.1, one_smul]
      · have h := (J_pair 1 (by norm_num) UA hUA (e4 2) _ (bd_single2 2 4 (Or.inr rfl)) (At 3 2) (At 3 3)
          (by rw [(pairA3 H).2.2, cP_eq2]) hdA3).1
        rw [h, num_A33.1, one_smul]
    · rw [alice_four H x hx]
      have hbd := Astar_bd x 4 (Or.inr (Or.inr rfl))
      exact Jblock 1 UA _ hbd.1 hbd.2

theorem Bstar_zero (b : Fin 5) : Bstar 0 b = Matrix.single b b 1 := by
  have hI0 : ∀ b i j : Fin 5, bZ 0 b i * bZ 0 b j * mBZ 0 b = if b = i ∧ b = j then (8 : ℤ) else 0 := by
    decide
  have hI : ∀ b i j : Fin 5, BIm 0 b i j = if b = i ∧ b = j then (8 : ℤ) else 0 := fun b i j => hI0 b i j
  rw [Bstar_int]; ext i j
  simp only [Matrix.smul_apply, map_apply, hI, Matrix.single_apply, smul_eq_mul]
  split_ifs <;> norm_num

theorem bob_int (H : CoordHyp At Bt η ϕ) (UB : Matrix (Fin kB) (Fin lB) ℂ) (hUB : UB * UBᴴ = 1)
    (hdB1 : Bt 1 3 - Bt 1 2 = Dsw hv UB) (hdB2 : Bt 2 3 - Bt 2 2 = Dsw kv UB)
    (y : Fin 3) (b : Fin 5) :
    Jmap kB lB (-1) UB * Bt y b = (Bstar y b ⊗ₖ (1 : Matrix (Fin kB) (Fin kB) ℂ)) * Jmap kB lB (-1) UB := by
  have hc : (-1 : ℂ) * (-1) = 1 := by norm_num
  have hy : y = 0 ∨ y = 1 ∨ y = 2 := by revert y; decide
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by revert b; decide
  rcases hy with rfl | rfl | rfl
  · rw [H.knownB b, coordProj_eq, ← Bstar_zero]
    have hbd := Bstar_bd 0 b (Or.inl rfl)
    exact Jblock (-1) UB _ hbd.1 hbd.2
  · obtain ⟨h0, h1, h4⟩ := bob_singles1 H
    have hHH : BlockDiag HH := by rw [HH_int]; exact blockDiag_int _ _ (by decide) (by decide)
    have hp := J_pair (-1) hc UB hUB hv HH hHH (Bt 1 2) (Bt 1 3) (pairB1 H).2.2 hdB1
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [h0]; have hbd := Bstar_bd 1 0 (Or.inr (Or.inl rfl)); exact Jblock (-1) UB _ hbd.1 hbd.2
    · rw [h1]; have hbd := Bstar_bd 1 1 (Or.inr (Or.inr (Or.inl rfl))); exact Jblock (-1) UB _ hbd.1 hbd.2
    · rw [hp.2, num_B13.2]; congr 3; ext i j; simp [Matrix.smul_apply]
    · rw [hp.1, num_B13.1]; congr 3; ext i j; simp [Matrix.smul_apply]; ring
    · rw [h4]; have hbd := Bstar_bd 1 4 (Or.inr (Or.inr (Or.inr rfl))); exact Jblock (-1) UB _ hbd.1 hbd.2
  · obtain ⟨h0, h1, h4⟩ := bob_singles2 H
    have hKK : BlockDiag KK := by rw [KK_int]; exact blockDiag_int _ _ (by decide) (by decide)
    have hp := J_pair (-1) hc UB hUB kv KK hKK (Bt 2 2) (Bt 2 3) (pairB2 H).2.2 hdB2
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · rw [h0]; have hbd := Bstar_bd 2 0 (Or.inr (Or.inl rfl)); exact Jblock (-1) UB _ hbd.1 hbd.2
    · rw [h1]; have hbd := Bstar_bd 2 1 (Or.inr (Or.inr (Or.inl rfl))); exact Jblock (-1) UB _ hbd.1 hbd.2
    · rw [hp.2, num_B23.2]; congr 3; ext i j; simp [Matrix.smul_apply]
    · rw [hp.1, num_B23.1]; congr 3; ext i j; simp [Matrix.smul_apply]; ring
    · rw [h4]; have hbd := Bstar_bd 2 4 (Or.inr (Or.inr (Or.inr rfl))); exact Jblock (-1) UB _ hbd.1 hbd.2

end Intertwine

/-! ### Imported tools from Corollary 2.4 -/

/-- The diagonal of `D` as a function. -/
def dval : Fin 5 → ℝ := ![2, 2, 2, 2, 1]

theorem psiStar_apply (i j : Fin 5) :
    psiStar (i, j) = if i = j then ((dval i / Real.sqrt 17 : ℝ) : ℂ) else 0 := by
  unfold psiStar
  by_cases h : i = j
  · subst h
    simp only [if_true]
    congr 2
    fin_cases i <;> simp [dval]
  · simp [h]

theorem star_psiStar : star psiStar = psiStar := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Pi.star_apply, psiStar_apply]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

theorem wip_eq (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = ∑ k, u x a k * dval k * v y b k := by
  unfold wip Dmat
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro k _
  have : (![2, 2, 2, 2, 1] : Fin 5 → ℝ) k = dval k := rfl
  rw [this]; ring

/-- `(A⋆ ⊗ B⋆) ψ⋆ = (u_xaᵀ D v_yb / √17) (u_xa ⊗ v_yb)`. -/
theorem ideal_mulVec (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    (Astar x a ⊗ₖ Bstar y b) *ᵥ psiStar =
      fun p => (((u x a p.1 * v y b p.2) * (wip x y a b / Real.sqrt 17) : ℝ) : ℂ) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Astar, Bstar, map_apply,
    vecMulVec_apply]
  rw [Fintype.sum_prod_type]
  simp only [psiStar_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [wip_eq, Finset.sum_div, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `⟨ψ⋆, f ⊗ g⟩ = Σ_k f_k D_kk g_k / √17` for real `f, g`. -/
theorem psiStar_dot_tensor (f g : Fin 5 → ℝ) (c : ℝ) :
    star psiStar ⬝ᵥ (fun p : Fin 5 × Fin 5 => (((f p.1 * g p.2) * c : ℝ) : ℂ)) =
      (((∑ k, f k * dval k * g k) / Real.sqrt 17 * c : ℝ) : ℂ) := by
  rw [star_psiStar]
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [psiStar_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_div, Finset.sum_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `⟨ψ⋆, (A⋆_xa ⊗ B⋆_yb) ψ⋆⟩ = p⋆(a, b | x, y)`. -/
theorem ideal_expectation (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    star psiStar ⬝ᵥ ((Astar x a ⊗ₖ Bstar y b) *ᵥ psiStar) = ((pStar x y a b : ℝ) : ℂ) := by
  rw [ideal_mulVec, psiStar_dot_tensor, ← wip_eq]
  congr 1
  unfold pStar
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 17 ≠ 0 := by positivity
  field_simp
  rw [h17]

open scoped ComplexOrder MatrixOrder in
theorem exists_purification {P : Type} [Fintype P] [DecidableEq P]
    (ρ : Matrix P P ℂ) (hρ : ρ.PosSemidef) :
    ∃ Ω : P × P → ℂ, WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)) = ρ := by
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  refine ⟨fun q => star (K q.2 q.1), ?_⟩
  unfold WildeQIT.partialTraceRight
  ext p p'
  rw [hK]
  simp only [of_apply, vecMulVec_apply, Pi.star_apply, star_star, mul_apply, star_eq_conjTranspose,
    conjTranspose_apply]

def tensorGen {κA κB ιE : Type} (φ : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    ((Fin 5 × κA) × (Fin 5 × κB)) × ιE → ℂ :=
  fun p => φ (p.1.1.1, p.1.2.1) * χ ((p.1.1.2, p.1.2.2), p.2)

theorem jointOp_tensorGen {κA κB ιE : Type} [Fintype κA] [DecidableEq κA] [Fintype κB]
    [DecidableEq κB] [Fintype ιE] [DecidableEq ιE]
    (X Y : Matrix (Fin 5) (Fin 5) ℂ) (φ : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    jointOp (X ⊗ₖ (1 : Matrix κA κA ℂ)) (Y ⊗ₖ (1 : Matrix κB κB ℂ)) *ᵥ tensorGen φ χ =
      tensorGen ((X ⊗ₖ Y) *ᵥ φ) χ := by
  funext p
  obtain ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, e⟩ := p
  simp only [jointOp, tensorGen, mulVec, dotProduct, kroneckerMap_apply, one_apply,
    Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro j' _
  ring

theorem tensorPsi_eq {κA κB ιE : Type} (χ : (κA × κB) × ιE → ℂ) :
    tensorPsi χ = tensorGen psiStar χ := rfl

theorem tensorGen_inner {κA κB ιE : Type} [Fintype κA] [Fintype κB] [Fintype ιE]
    (φ φ' : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    star (tensorGen φ χ) ⬝ᵥ tensorGen φ' χ = (star φ ⬝ᵥ φ') * (star χ ⬝ᵥ χ) := by
  have h1 : (star φ ⬝ᵥ φ') * (star χ ⬝ᵥ χ) =
      ∑ q : (Fin 5 × Fin 5) × ((κA × κB) × ιE),
        star (φ q.1) * φ' q.1 * (star (χ q.2) * χ q.2) := by
    simp only [dotProduct, Pi.star_apply]
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [h1]
  let e : ((Fin 5 × κA) × (Fin 5 × κB)) × ιE ≃ (Fin 5 × Fin 5) × ((κA × κB) × ιE) :=
    (Equiv.prodCongr (Equiv.prodProdProdComm (Fin 5) κA (Fin 5) κB) (Equiv.refl ιE)).trans
      (Equiv.prodAssoc _ _ _)
  refine Fintype.sum_equiv e _ _ (fun q => ?_)
  obtain ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, c⟩ := q
  simp only [tensorGen, Pi.star_apply, star_mul', e, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodProdProdComm_apply, Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.map]
  ring

theorem star_dot_self_of_vnorm {n : Type} [Fintype n] (χ : n → ℂ) (h : vnorm χ = 1) :
    star χ ⬝ᵥ χ = 1 := by
  unfold vnorm at h
  have hs : ∑ i, ‖χ i‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ i, ‖χ i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    have := Real.sq_sqrt h0
    rw [h] at this
    linarith
  have : star χ ⬝ᵥ χ = ((∑ i, ‖χ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  rw [this, hs]; simp

/-- An isometry preserves inner products. -/
theorem isometry_inner {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (a b : n → ℂ) :
    star (W *ᵥ a) ⬝ᵥ (W *ᵥ b) = star a ⬝ᵥ b := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hW, one_mulVec]

/-- `W_A ⊗ W_B ⊗ I_E` is an isometry. -/
theorem extractionMap_isometry {ιA ιB κA κB ιE : Type} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype κA] [Fintype κB] [Fintype ιE] [DecidableEq ιE]
    (WA : Matrix (Fin 5 × κA) ιA ℂ) (WB : Matrix (Fin 5 × κB) ιB ℂ)
    (hA : IsIsometry WA) (hB : IsIsometry WB) :
    (extractionMap ιE WA WB)ᴴ * extractionMap ιE WA WB = 1 := by
  unfold extractionMap
  unfold IsIsometry at hA hB
  rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, hA, hB, conjTranspose_one, one_mul, one_kronecker_one,
    one_kronecker_one]


/-! ### The local isometries -/

/-- `ι : ℂ^k → ℂ^{k+n}` (first coordinates). -/
def iota (k n : ℕ) : Matrix (Fin (k + n)) (Fin k) ℂ :=
  Matrix.of fun m κ => if m = Fin.castAdd n κ then 1 else 0

/-- The complement embedding `a ↦ |0⟩ ⊗ |k + e(a)⟩`. -/
def E2mat {ι : Type} [Fintype ι] (k n : ℕ) (e : ι ≃ Fin n) : Matrix (Fin 5 × Fin (k + n)) ι ℂ :=
  Matrix.of fun p a => if p.1 = 0 ∧ p.2 = Fin.natAdd k (e a) then 1 else 0

/-- The local isometry `W = (1 ⊗ ι) J C + E₂ (1 − s)`. -/
def Wmat {ι : Type} [Fintype ι] [DecidableEq ι] {k l n : ℕ} (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ)
    (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ) (s : Matrix ι ι ℂ) (e : ι ≃ Fin n) :
    Matrix (Fin 5 × Fin (k + n)) ι ℂ :=
  ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C + E2mat k n e * (1 - s)

theorem iota_iso (k n : ℕ) : (iota k n)ᴴ * iota k n = 1 := by
  ext a b
  simp only [iota, mul_apply, conjTranspose_apply, of_apply, star_ite01, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply, Fin.castAdd_inj, eq_comm]

theorem iota_E2 {ι : Type} [Fintype ι] (k n : ℕ) (e : ι ≃ Fin n) :
    ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ * E2mat k n e = 0 := by
  ext ⟨i, κ⟩ a
  simp only [mul_apply, conjTranspose_apply, kroneckerMap_apply, iota, E2mat, of_apply, one_apply,
    Fintype.sum_prod_type, Matrix.zero_apply]
  apply Finset.sum_eq_zero; intro i' _
  apply Finset.sum_eq_zero; intro m _
  by_cases h1 : m = Fin.castAdd n κ
  · subst h1
    have : ¬ (Fin.castAdd n κ = Fin.natAdd k (e a)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [this]
  · simp [h1]

theorem E2_iso {ι : Type} [Fintype ι] [DecidableEq ι] (k n : ℕ) (e : ι ≃ Fin n) :
    (E2mat k n e)ᴴ * E2mat k n e = 1 := by
  ext a b
  simp only [mul_apply, conjTranspose_apply, E2mat, of_apply, star_ite01, Fintype.sum_prod_type,
    ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_apply,
    Fin.natAdd_inj, e.apply_eq_iff_eq, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem Wmat_iso {ι : Type} [Fintype ι] [DecidableEq ι] {k l n : ℕ}
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (hJ : Jᴴ * J = 1)
    (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ) (s : Matrix ι ι ℂ) (hC : Cᴴ * C = s)
    (hs : sᴴ = s) (hss : s * s = s) (e : ι ≃ Fin n) :
    (Wmat J C s e)ᴴ * Wmat J C s e = 1 := by
  have h1 : ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, iota_iso,
      one_kronecker_one]
  have h2 := iota_E2 k n e
  have h2' : (E2mat k n e)ᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) = 0 := by
    rw [← conjTranspose_conjTranspose ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n), ← conjTranspose_mul, h2,
      conjTranspose_zero]
  have h3 := E2_iso k n e
  have h1s : (1 - s)ᴴ = 1 - s := by rw [conjTranspose_sub, conjTranspose_one, hs]
  have h1s2 : (1 - s) * (1 - s) = 1 - s := by
    simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hss]; abel
  unfold Wmat
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, h1s]
  simp only [Matrix.add_mul, Matrix.mul_add]
  have e1 : Cᴴ * (Jᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ) *
      (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C) = s := by
    calc _ = Cᴴ * (Jᴴ * (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)) * J) * C := by
          simp only [Matrix.mul_assoc]
      _ = s := by rw [h1, Matrix.mul_one, hJ, Matrix.mul_one, hC]
  have e2 : Cᴴ * (Jᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ) * (E2mat k n e * (1 - s)) = 0 := by
    calc _ = Cᴴ * (Jᴴ * (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)ᴴ * E2mat k n e)) * (1 - s) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2]; simp
  have e3 : (1 - s) * (E2mat k n e)ᴴ * (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C) = 0 := by
    calc _ = (1 - s) * ((E2mat k n e)ᴴ * ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n)) * J * C := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2']; simp
  have e4 : (1 - s) * (E2mat k n e)ᴴ * (E2mat k n e * (1 - s)) = 1 - s := by
    calc _ = (1 - s) * ((E2mat k n e)ᴴ * E2mat k n e) * (1 - s) := by simp only [Matrix.mul_assoc]
      _ = 1 - s := by rw [h3, Matrix.mul_one, h1s2]
  rw [e1, e2, e3, e4]; abel

/-! ### Extracted vectors -/

theorem kron_iota_tensorGen {kA kA' kB kB' ιE : Type} [Fintype kA] [Fintype kB] [Fintype ιE] [DecidableEq ιE]
    (P : Matrix kA' kA ℂ) (Q : Matrix kB' kB ℂ) (φ : Fin 5 × Fin 5 → ℂ) (χ : (kA × kB) × ιE → ℂ) :
    ((((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ P) ⊗ₖ ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ Q)) ⊗ₖ
        (1 : Matrix ιE ιE ℂ)) *ᵥ tensorGen φ χ =
      tensorGen φ (((P ⊗ₖ Q) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ χ) := by
  funext ⟨⟨⟨i, m⟩, ⟨j, m'⟩⟩, e⟩
  rw [kron3_apply]
  simp only [tensorGen, mulVec, dotProduct, kroneckerMap_apply, one_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro κ _
  apply Finset.sum_congr rfl; intro κ' _
  ring

theorem psiStar_cs (i j : Fin 4) :
    psiStar (i.castSucc, j.castSucc) = if i = j then ((2 / Real.sqrt 17 : ℝ) : ℂ) else 0 := by
  rw [psiStar_apply]
  by_cases h : i = j
  · subst h; simp only [if_true]; congr 2; fin_cases i <;> rfl
  · simp [h, Fin.castSucc_inj]

theorem psiStar_last : psiStar (Fin.last 4, Fin.last 4) = ((1 / Real.sqrt 17 : ℝ) : ℂ) := by
  rw [psiStar_apply]; simp only [if_true]; rfl

theorem psiStar_mixed1 (i : Fin 4) : psiStar (i.castSucc, Fin.last 4) = 0 := by
  rw [psiStar_apply]; simp

theorem psiStar_mixed2 (i : Fin 4) : psiStar (Fin.last 4, i.castSucc) = 0 := by
  rw [psiStar_apply]; simp

theorem JJ_c3vec {kA lA kB lB : ℕ} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ)
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ)
    (hamp : ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ϕ = (1 / 2 : ℂ) • η) :
    ((Jmap kA lA 1 UA ⊗ₖ Jmap kB lB (-1) UB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ c3vec η ϕ =
      tensorGen psiStar (((Real.sqrt 17 / 2 : ℝ) : ℂ) • η) := by
  have h17 : (Real.sqrt 17 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 17 := by positivity
    exact_mod_cast this.ne'
  funext ⟨⟨⟨i5, κ⟩, ⟨j5, κ'⟩⟩, e⟩
  rw [kron3_apply]
  simp only [tensorGen, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Fintype.sum_prod_type]
  induction i5 using Fin.lastCases with
  | last =>
    induction j5 using Fin.lastCases with
    | last =>
      have := congrFun hamp ((κ, κ'), e)
      rw [kron3_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul, kroneckerMap_apply, Matrix.neg_apply] at this
      simp only [Jmap_inl, Jmap_inr, ne_cs1, false_and, if_false, zero_mul, Finset.sum_const_zero,
        zero_add, if_true, c3vec, mul_zero, add_zero, psiStar_last]
      calc ∑ x, ∑ y, 1 * UA κ x * (-1 * UB κ' y) * ϕ ((x, y), e)
          = ∑ x, ∑ y, UA κ x * -UB κ' y * ϕ ((x, y), e) := by
            apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
        _ = 1 / 2 * η ((κ, κ'), e) := this
        _ = _ := by push_cast; field_simp
    | cast j =>
      simp [c3vec, psiStar_mixed2]
      left; exact psiStar_mixed2 j
  | cast i =>
    induction j5 using Fin.lastCases with
    | last =>
      simp [c3vec, psiStar_mixed1]
      left; exact psiStar_mixed1 i
    | cast j =>
      simp only [Jmap_inl, Jmap_inr, ne_cs2, if_false, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, c3vec, Fin.castSucc_inj, psiStar_cs]
      by_cases h : i = j
      · subst h
        simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, if_true,
          Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_ite_irrel,
          Finset.sum_const_zero, eq_comm]
        simp
        push_cast; field_simp
      · simp [h, ite_and]

/-! ### Transferring the C.1/C.2 structure to every purification -/

theorem sum_single {P : Type} [Fintype P] [DecidableEq P] (x : P) (v : P → ℂ) :
    ∑ y, (Pi.single x (1 : ℂ) : P → ℂ) y * v y = v x := by
  simp [Pi.single_apply]

theorem c3_transfer {kA lA kB lB : ℕ} {E0 E : Type} [Fintype E0] [Fintype E]
    (Ω0' : (XS kA lA × XS kB lB) × E0 → ℂ) (Ω' : (XS kA lA × XS kB lB) × E → ℂ)
    (hρ : WildeQIT.partialTraceRight (vecMulVec Ω0' (star Ω0')) =
      WildeQIT.partialTraceRight (vecMulVec Ω' (star Ω')))
    (η0 : (Fin kA × Fin kB) × E0 → ℂ) (ϕ0 : (Fin lA × Fin lB) × E0 → ℂ) (h0 : Ω0' = c3vec η0 ϕ0)
    (UA : Matrix (Fin kA) (Fin lA) ℂ) (UB : Matrix (Fin kB) (Fin lB) ℂ) [DecidableEq E0] [DecidableEq E]
    (hamp0 : ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix E0 E0 ℂ)) *ᵥ ϕ0 = (1 / 2 : ℂ) • η0) :
    Ω' = c3vec (fun z : (Fin kA × Fin kB) × E => Ω' ((Sum.inl (0, z.1.1), Sum.inl (0, z.1.2)), z.2))
      (fun z : (Fin lA × Fin lB) × E => Ω' ((Sum.inr z.1.1, Sum.inr z.1.2), z.2)) ∧
    ((UA ⊗ₖ (-UB)) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ
      (fun z : (Fin lA × Fin lB) × E => Ω' ((Sum.inr z.1.1, Sum.inr z.1.2), z.2)) =
      (1 / 2 : ℂ) • (fun z : (Fin kA × Fin kB) × E => Ω' ((Sum.inl (0, z.1.1), Sum.inl (0, z.1.2)), z.2)) := by
  -- single entries vanish
  have hzero : ∀ x, (∀ e0, Ω0' (x, e0) = 0) → ∀ e, Ω' (x, e) = 0 := by
    intro x hx e
    have := transfer Ω0' Ω' hρ (Pi.single x 1) (fun e0 => by rw [sum_single]; exact hx e0) e
    rwa [sum_single] at this
  have hequal : ∀ x y, (∀ e0, Ω0' (x, e0) = Ω0' (y, e0)) → ∀ e, Ω' (x, e) = Ω' (y, e) := by
    intro x y hxy e
    have := transfer Ω0' Ω' hρ (Pi.single x 1 - Pi.single y 1) (fun e0 => by
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single]; rw [hxy, sub_self]) e
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single] at this
    exact sub_eq_zero.mp this
  constructor
  · funext ⟨⟨p, q⟩, e⟩
    rcases p with ⟨i, κ⟩ | l <;> rcases q with ⟨j, κ'⟩ | l'
    · by_cases hij : i = j
      · subst hij
        simp only [c3vec, if_true]
        exact hequal _ _ (fun e0 => by rw [h0]; simp [c3vec]) e
      · simp only [c3vec, hij, if_false]
        exact hzero _ (fun e0 => by rw [h0]; simp [c3vec, hij]) e
    · simp only [c3vec]; exact hzero _ (fun e0 => by rw [h0]; simp [c3vec]) e
    · simp only [c3vec]; exact hzero _ (fun e0 => by rw [h0]; simp [c3vec]) e
    · simp only [c3vec]
  · funext ⟨⟨κ, κ'⟩, e⟩
    rw [kron3_apply, Pi.smul_apply, smul_eq_mul]
    let f : XS kA lA × XS kB lB → ℂ := fun z => (match z with
      | (Sum.inr l, Sum.inr l') => UA κ l * (-UB) κ' l'
      | _ => 0) - (1 / 2 : ℂ) * (Pi.single (Sum.inl (0, κ), Sum.inl (0, κ')) (1 : ℂ) :
        XS kA lA × XS kB lB → ℂ) z
    have hf : ∀ {E1 : Type} [Fintype E1] (W : (XS kA lA × XS kB lB) × E1 → ℂ) (e1 : E1),
        ∑ z, f z * W (z, e1) = (∑ l, ∑ l', UA κ l * (-UB) κ' l' * W ((Sum.inr l, Sum.inr l'), e1)) -
          1 / 2 * W ((Sum.inl (0, κ), Sum.inl (0, κ')), e1) := by
      intro E1 _ W e1
      simp only [f, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
        simp only [Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      · rw [show ∑ z, 1 / 2 * (Pi.single (Sum.inl (0, κ), Sum.inl (0, κ')) (1 : ℂ) :
            XS kA lA × XS kB lB → ℂ) z * W (z, e1) = 1 / 2 * ∑ z, (Pi.single (Sum.inl (0, κ),
            Sum.inl (0, κ')) (1 : ℂ) : XS kA lA × XS kB lB → ℂ) z * W (z, e1) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring, sum_single]
    have := transfer Ω0' Ω' hρ f (fun e0 => by
      rw [hf, h0]
      have h1 := congrFun hamp0 ((κ, κ'), e0)
      rw [kron3_apply, Pi.smul_apply, smul_eq_mul] at h1
      simp only [c3vec, if_true]
      rw [h1, sub_self]) e
    rw [hf, sub_eq_zero] at this
    exact this

theorem herm_partialTrace {ιA ιB : Type} [Fintype ιB] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (hρ : ρᴴ = ρ) : (WildeQIT.partialTraceRight ρ)ᴴ = WildeQIT.partialTraceRight ρ := by
  ext i j
  simp only [conjTranspose_apply, WildeQIT.partialTraceRight, of_apply, star_sum]
  apply Finset.sum_congr rfl; intro k _
  have := congrFun (congrFun hρ (i, k)) (j, k)
  simpa [conjTranspose_apply] using this

theorem herm_partialTraceL {ιA ιB : Type} [Fintype ιA] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (hρ : ρᴴ = ρ) : (WildeQIT.partialTraceLeft ρ)ᴴ = WildeQIT.partialTraceLeft ρ := by
  ext i j
  simp only [conjTranspose_apply, WildeQIT.partialTraceLeft, of_apply, star_sum]
  apply Finset.sum_congr rfl; intro k _
  have := congrFun (congrFun hρ (k, i)) (k, j)
  simpa [conjTranspose_apply] using this

/-! ### The coordinate hypotheses for a purification -/

theorem mkCoordHyp (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω) (sA : Matrix S.Alice S.Alice ℂ) (sB : Matrix S.Bob S.Bob ℂ)
    (hsA : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    (hsB : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)))))
    {kA lA kB lB : ℕ} (CA : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) S.Alice ℂ)
    (CB : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) S.Bob ℂ)
    (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ)
    (hCA1 : CA * CAᴴ = 1) (hCA2 : CAᴴ * CA = sA) (hCB1 : CB * CBᴴ = 1) (hCB2 : CBᴴ * CB = sB)
    (hQ : ∀ i, CB * (sB * (S.bobMeasurement 0).effect i * sB) * CBᴴ = coordProj i)
    (hΩ' : ((CA ⊗ₖ CB) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω = c3vec η ϕ)
    (hA : ∀ x a, (x.val ≤ 1 ∨ a.val ≤ 1) →
      CA * (sA * (S.aliceMeasurement x).effect a * sA) * CAᴴ = blockOf (Astar x a)) :
    CoordHyp (fun x a => CA * (sA * (S.aliceMeasurement x).effect a * sA) * CAᴴ)
      (fun y b => CB * (sB * (S.bobMeasurement y).effect b * sB) * CBᴴ) η ϕ := by
  have hsA2 : sA * sA = sA := hsA.2.1
  have hsB2 : sB * sB = sB := hsB.2.1
  have hsAH : sAᴴ = sA := hsA.1
  have hsBH : sBᴴ = sB := hsB.1
  have hCAs : CA * sA = CA := by rw [← hCA2, ← Matrix.mul_assoc, hCA1, Matrix.one_mul]
  have hCBs : CB * sB = CB := by rw [← hCB2, ← Matrix.mul_assoc, hCB1, Matrix.one_mul]
  have hΩA := W59C2.aliceOp_supp Ω sA hsA
  have hΩB := W59C2.bobOp_supp Ω sB hsB
  set At : Fin 4 → Fin 5 → Matrix (W59C2.XS kA lA) (W59C2.XS kA lA) ℂ :=
    fun x a => CA * (sA * (S.aliceMeasurement x).effect a * sA) * CAᴴ with hAt
  set Bt : Fin 3 → Fin 5 → Matrix (W59C2.XS kB lB) (W59C2.XS kB lB) ℂ :=
    fun y b => CB * (sB * (S.bobMeasurement y).effect b * sB) * CBᴴ with hBt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y a b hl
    have e1 : (jointOp (sA * (S.aliceMeasurement x).effect a * sA)
        (sB * (S.bobMeasurement y).effect b * sB) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) =
        jointOp sA sB * jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) *
          jointOp sA sB := by
      rw [W59C2.jointOp_mul, W59C2.jointOp_mul]
    have e2 : (jointOp sA sB : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = Ω := by
      rw [← W59C2.aliceOp_bobOp, ← mulVec_mulVec, hΩB, hΩA]
    have hJ : (jointOp (sA * (S.aliceMeasurement x).effect a * sA)
        (sB * (S.bobMeasurement y).effect b * sB) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
      rw [e1, ← mulVec_mulVec, e2, ← mulVec_mulVec, W59C2.perfect_zero S hS Ω hΩ x y a b hl,
        mulVec_zero]
    rw [← hΩ', hAt, hBt]
    simp only []
    rw [W59C2.restrict_zero CA CB _ _ (by rw [hCA2, Matrix.mul_assoc, hsA2])
      (by rw [hCB2, Matrix.mul_assoc, hsB2]), hJ, mulVec_zero]
  · intro X hX
    rw [← hΩ'] at hX
    have h1 := congrArg (fun v => ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) hX
    simp only [mulVec_zero] at h1
    rw [mulVec_mulVec, mulVec_mulVec, W59C2.conj_kron CA CB X sB hCB2, ← mulVec_mulVec, hΩB] at h1
    have h2 := W59C2.faithful_A Ω sA hsA _ h1
    rw [Matrix.mul_assoc, hCAs] at h2
    calc X = (CA * CAᴴ) * X * (CA * CAᴴ) := by rw [hCA1, Matrix.one_mul, Matrix.mul_one]
      _ = CA * (CAᴴ * X * CA) * CAᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
  · intro Y hY
    rw [← hΩ'] at hY
    have h1 := congrArg (fun v => ((CAᴴ ⊗ₖ CBᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ v) hY
    simp only [mulVec_zero] at h1
    rw [mulVec_mulVec, mulVec_mulVec, W59C2.conj_kronB CA CB Y sA hCA2, ← mulVec_mulVec, hΩA] at h1
    have h2 := W59C2.faithful_B Ω sB hsB _ h1
    rw [Matrix.mul_assoc, hCBs] at h2
    calc Y = (CB * CBᴴ) * Y * (CB * CBᴴ) := by rw [hCB1, Matrix.one_mul, Matrix.mul_one]
      _ = CB * (CBᴴ * Y * CB) * CBᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]
  · intro x
    simp only [hAt]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      (S.aliceMeasurement x).complete, Matrix.mul_one, hsA2, hCAs, hCA1]
  · intro y
    simp only [hBt]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      (S.bobMeasurement y).complete, Matrix.mul_one, hsB2, hCBs, hCB1]
  · intro x a
    simp only [hAt]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hsAH, ((S.aliceMeasurement x).positive a).1]
    simp only [Matrix.mul_assoc]
  · intro y b
    simp only [hBt]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hsBH, ((S.bobMeasurement y).positive b).1]
    simp only [Matrix.mul_assoc]
  · intro x a h; exact hA x a h
  · intro i; exact hQ i


theorem ideal_psi_norm : star psiStar ⬝ᵥ psiStar = 1 := by
  rw [star_psiStar]
  simp only [dotProduct, Fintype.sum_prod_type, psiStar_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_eq']
  rw [Fin.sum_univ_five]
  have h17 : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 17 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 17 := by positivity
    exact_mod_cast this.ne'
  simp only [show dval 0 = 2 from rfl, show dval 1 = 2 from rfl, show dval 2 = 2 from rfl,
    show dval 3 = 2 from rfl, show dval 4 = 1 from rfl]
  push_cast
  field_simp
  rw [h17]; norm_num

/-! ### Final assembly lemmas -/

theorem Astar_idem (x : Fin 4) (a : Fin 5) : Astar x a * Astar x a = Astar x a := by
  have h : ∀ x a, AIm x a * AIm x a = 2 • AIm x a := by decide
  have hc : ∀ i j, (∑ k, (AIm x a i k : ℂ) * AIm x a k j) = 2 * AIm x a i j := by
    intro i j
    have := congrFun (congrFun (h x a) i) j
    simp only [mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact_mod_cast this
  rw [Astar_int]
  ext i j
  simp only [Matrix.smul_apply, mul_apply, map_apply, smul_eq_mul]
  rw [show ∑ k, 1 / 2 * (AIm x a i k : ℂ) * (1 / 2 * AIm x a k j) =
      1 / 4 * ∑ k, (AIm x a i k : ℂ) * AIm x a k j by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring, hc]
  ring

theorem Bstar_idem (y : Fin 3) (b : Fin 5) : Bstar y b * Bstar y b = Bstar y b := by
  have h : ∀ y b, BIm y b * BIm y b = 8 • BIm y b := by decide
  have hc : ∀ i j, (∑ k, (BIm y b i k : ℂ) * BIm y b k j) = 8 * BIm y b i j := by
    intro i j
    have := congrFun (congrFun (h y b) i) j
    simp only [mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact_mod_cast this
  rw [Bstar_int]
  ext i j
  simp only [Matrix.smul_apply, mul_apply, map_apply, smul_eq_mul]
  rw [show ∑ k, 1 / 8 * (BIm y b i k : ℂ) * (1 / 8 * BIm y b k j) =
      1 / 64 * ∑ k, (BIm y b i k : ℂ) * BIm y b k j by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring, hc]
  ring

open scoped ComplexOrder in
theorem povm_compl {ι : Type} [Fintype ι] [DecidableEq ι] (E : Fin 5 → Matrix ι ι ℂ)
    (hE : ∀ t, (E t).PosSemidef) (hsum : ∑ t, E t = 1) (a : Fin 5) : (1 - E a).PosSemidef := by
  have : 1 - E a = ∑ t ∈ Finset.univ.erase a, E t := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; abel
  rw [this]
  exact Matrix.posSemidef_sum _ (fun t _ => hE t)

theorem compressed_idem {ι : Type} [Fintype ι] [DecidableEq ι] {k l : ℕ}
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (hJ : Jᴴ * J = 1)
    (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ) (s M : Matrix ι ι ℂ) (hC : Cᴴ * C = s)
    (hCC : C * Cᴴ = 1) (hss : s * s = s) (X : Matrix (Fin 5) (Fin 5) ℂ) (hX : X * X = X)
    (hint : J * (C * (s * M * s) * Cᴴ) = (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J) :
    (s * M * s) * (s * M * s) = s * M * s := by
  set At := C * (s * M * s) * Cᴴ with hAt
  have hAt' : At = Jᴴ * (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J := by
    rw [Matrix.mul_assoc, ← hint, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have hAA : At * At = At := by
    calc At * At = Jᴴ * ((X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * (J * At)) := by
          rw [hAt']; simp only [Matrix.mul_assoc]
      _ = Jᴴ * ((X * X) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J := by
          rw [hint, ← Matrix.mul_assoc (X ⊗ₖ _), ← mul_kronecker_mul, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = At := by rw [hX, hAt']
  have hsMs : Cᴴ * At * C = s * M * s := by
    rw [hAt]
    calc Cᴴ * (C * (s * M * s) * Cᴴ) * C = (Cᴴ * C) * (s * M * s) * (Cᴴ * C) := by
          simp only [Matrix.mul_assoc]
      _ = s * M * s := by
          rw [hC]; simp only [Matrix.mul_assoc]; rw [hss, ← Matrix.mul_assoc s s, hss]
  rw [← hsMs]
  calc Cᴴ * At * C * (Cᴴ * At * C) = Cᴴ * At * (C * Cᴴ) * At * C := by simp only [Matrix.mul_assoc]
    _ = Cᴴ * At * C := by rw [hCC, Matrix.mul_one, Matrix.mul_assoc Cᴴ At At, hAA]

theorem vnorm_of_dot {n : Type} [Fintype n] (χ : n → ℂ) (h : star χ ⬝ᵥ χ = 1) : vnorm χ = 1 := by
  unfold vnorm
  have : ((∑ i, ‖χ i‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; simp only [dotProduct, Pi.star_apply]; push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  have h1 : (∑ i, ‖χ i‖ ^ 2 : ℝ) = 1 := by exact_mod_cast this
  rw [h1, Real.sqrt_one]

theorem W_s {ι : Type} [Fintype ι] [DecidableEq ι] {k l n : ℕ}
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ)
    (s : Matrix ι ι ℂ) (e : ι ≃ Fin n) (hCs : C * s = C) (hss : s * s = s) :
    Wmat J C s e * s = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C := by
  unfold Wmat
  rw [Matrix.add_mul, Matrix.mul_assoc _ C s, hCs, Matrix.mul_assoc (E2mat k n e), Matrix.sub_mul,
    Matrix.one_mul, hss, sub_self, Matrix.mul_zero, add_zero]

theorem W_eff {ι : Type} [Fintype ι] [DecidableEq ι] {k l n : ℕ}
    (J : Matrix (Fin 5 × Fin k) ((Fin 4 × Fin k) ⊕ Fin l) ℂ) (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) ι ℂ)
    (s M : Matrix ι ι ℂ) (e : ι ≃ Fin n) (hCs : C * s = C) (hss : s * s = s) (hC : Cᴴ * C = s)
    (h14 : (1 - s) * M * s = 0) (X : Matrix (Fin 5) (Fin 5) ℂ)
    (hint : J * (C * (s * M * s) * Cᴴ) = (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J) :
    Wmat J C s e * M * s = (X ⊗ₖ (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℂ)) * (Wmat J C s e * s) := by
  rw [W_s J C s e hCs hss]
  have h1 : Wmat J C s e * M * s = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * (C * M * s) := by
    unfold Wmat
    rw [Matrix.add_mul, Matrix.add_mul]
    have : E2mat k n e * (1 - s) * M * s = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - s), h14, Matrix.mul_zero]
    rw [this, add_zero]; simp only [Matrix.mul_assoc]
  have h2 : C * M * s = C * (s * M * s) * Cᴴ * C := by
    calc C * M * s = (C * s) * M * (s * s) := by rw [hCs, hss]
      _ = C * (s * M * s) * s := by simp only [Matrix.mul_assoc]
      _ = C * (s * M * s) * Cᴴ * C := by rw [Matrix.mul_assoc _ Cᴴ C, hC]
  rw [h1, h2]
  calc ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * (C * (s * M * s) * Cᴴ * C)
      = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * (J * (C * (s * M * s) * Cᴴ)) * C := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * (X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * J * C := by
        rw [hint]; simp only [Matrix.mul_assoc]
    _ = (X ⊗ₖ (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℂ)) * (((1 : Matrix (Fin 5) (Fin 5) ℂ) ⊗ₖ iota k n) * J * C) := by
        rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
        rw [show X ⊗ₖ iota k n = (X * 1) ⊗ₖ ((1 : Matrix (Fin (k + n)) (Fin (k + n)) ℂ) * iota k n) by
          rw [Matrix.mul_one, Matrix.one_mul], mul_kronecker_mul]
        simp only [Matrix.mul_assoc]

theorem kron3_mul {A A' A'' B B' B'' ιE : Type} [Fintype A'] [Fintype A''] [Fintype B'] [Fintype B'']
    [Fintype ιE] [DecidableEq ιE]
    (P : Matrix A A' ℂ) (Q : Matrix B B' ℂ) (P' : Matrix A' A'' ℂ) (Q' : Matrix B' B'' ℂ) :
    ((P ⊗ₖ Q) ⊗ₖ (1 : Matrix ιE ιE ℂ)) * ((P' ⊗ₖ Q') ⊗ₖ (1 : Matrix ιE ιE ℂ)) =
      ((P * P') ⊗ₖ (Q * Q')) ⊗ₖ (1 : Matrix ιE ιE ℂ) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul]

end W59G



namespace W59D

open SelfTestG5 W59C2 W59G

/-! ## Lemma C.1: setting -/

/-- The standing hypotheses. -/
structure Setup (S : SelfTestG5.QPR.Strategy G5) {ιE : Type} [Fintype ιE] [DecidableEq ιE]
    (Ω : (S.Alice × S.Bob) × ιE → ℂ) (sA : Matrix S.Alice S.Alice ℂ) (sB : Matrix S.Bob S.Bob ℂ) :
    Prop where
  hS : S.winProbability = 1
  hΩ : IsPurification S.state.matrix Ω
  hsA : IsSupportProj sA (reducedA (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))))
  hsB : IsSupportProj sB (reducedB (WildeQIT.partialTraceRight (vecMulVec Ω (star Ω))))

/-- Compressed effects. -/
def Ac (S : SelfTestG5.QPR.Strategy G5) (sA : Matrix S.Alice S.Alice ℂ) (x : Fin 4) (a : Fin 5) :
    Matrix S.Alice S.Alice ℂ := sA * (S.aliceMeasurement x).effect a * sA

def Bc (S : SelfTestG5.QPR.Strategy G5) (sB : Matrix S.Bob S.Bob ℂ) (y : Fin 3) (b : Fin 5) :
    Matrix S.Bob S.Bob ℂ := sB * (S.bobMeasurement y).effect b * sB

/-- Coarse sums. -/
def AS (S : SelfTestG5.QPR.Strategy G5) (sA : Matrix S.Alice S.Alice ℂ) (x : Fin 4) (T : Finset (Fin 5)) :
    Matrix S.Alice S.Alice ℂ := ∑ a ∈ T, Ac S sA x a

def BS (S : SelfTestG5.QPR.Strategy G5) (sB : Matrix S.Bob S.Bob ℂ) (y : Fin 3) (T : Finset (Fin 5)) :
    Matrix S.Bob S.Bob ℂ := ∑ b ∈ T, Bc S sB y b

section Basic

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

/-- Agreement of an Alice operator with a Bob operator on `Ω`. -/
def Agr (Ω : (S.Alice × S.Bob) × ιE → ℂ) (X : Matrix S.Alice S.Alice ℂ) (Y : Matrix S.Bob S.Bob ℂ) : Prop :=
  (aliceOp X : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = (bobOp Y : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω

theorem sA_idem (H : Setup S Ω sA sB) : sA * sA = sA := H.hsA.2.1
theorem sB_idem (H : Setup S Ω sA sB) : sB * sB = sB := H.hsB.2.1
theorem sA_herm (H : Setup S Ω sA sB) : sAᴴ = sA := H.hsA.1
theorem sB_herm (H : Setup S Ω sA sB) : sBᴴ = sB := H.hsB.1

theorem Ac_left (H : Setup S Ω sA sB) (x : Fin 4) (a : Fin 5) : sA * Ac S sA x a = Ac S sA x a := by
  unfold Ac; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sA_idem H]
theorem Ac_right (H : Setup S Ω sA sB) (x : Fin 4) (a : Fin 5) : Ac S sA x a * sA = Ac S sA x a := by
  unfold Ac; rw [Matrix.mul_assoc, sA_idem H]
theorem Bc_left (H : Setup S Ω sA sB) (y : Fin 3) (b : Fin 5) : sB * Bc S sB y b = Bc S sB y b := by
  unfold Bc; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, sB_idem H]
theorem Bc_right (H : Setup S Ω sA sB) (y : Fin 3) (b : Fin 5) : Bc S sB y b * sB = Bc S sB y b := by
  unfold Bc; rw [Matrix.mul_assoc, sB_idem H]

theorem Ac_sum (H : Setup S Ω sA sB) (x : Fin 4) : ∑ a, Ac S sA x a = sA := by
  unfold Ac; rw [← Matrix.sum_mul, ← Matrix.mul_sum, (S.aliceMeasurement x).complete, Matrix.mul_one,
    sA_idem H]
theorem Bc_sum (H : Setup S Ω sA sB) (y : Fin 3) : ∑ b, Bc S sB y b = sB := by
  unfold Bc; rw [← Matrix.sum_mul, ← Matrix.mul_sum, (S.bobMeasurement y).complete, Matrix.mul_one,
    sB_idem H]

open scoped ComplexOrder in
theorem Ac_psd (H : Setup S Ω sA sB) (x : Fin 4) (a : Fin 5) : (Ac S sA x a).PosSemidef := by
  have := ((S.aliceMeasurement x).positive a).conjTranspose_mul_mul_same sA
  rwa [sA_herm H] at this
open scoped ComplexOrder in
theorem Bc_psd (H : Setup S Ω sA sB) (y : Fin 3) (b : Fin 5) : (Bc S sB y b).PosSemidef := by
  have := ((S.bobMeasurement y).positive b).conjTranspose_mul_mul_same sB
  rwa [sB_herm H] at this

theorem Ac_herm (H : Setup S Ω sA sB) (x : Fin 4) (a : Fin 5) : (Ac S sA x a)ᴴ = Ac S sA x a :=
  (Ac_psd H x a).1
theorem Bc_herm (H : Setup S Ω sA sB) (y : Fin 3) (b : Fin 5) : (Bc S sB y b)ᴴ = Bc S sB y b :=
  (Bc_psd H y b).1

theorem suppA (H : Setup S Ω sA sB) : (aliceOp sA : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = Ω :=
  W59C2.aliceOp_supp Ω sA H.hsA
theorem suppB (H : Setup S Ω sA sB) : (bobOp sB : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = Ω :=
  W59C2.bobOp_supp Ω sB H.hsB

theorem jointOp_comm (X : Matrix S.Alice S.Alice ℂ) (Y : Matrix S.Bob S.Bob ℂ) :
    (aliceOp X : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) * bobOp Y = bobOp Y * aliceOp X := by
  rw [aliceOp_bobOp, bobOp_aliceOp]

/-- Losing joint effects annihilate `Ω`. -/
theorem zero_of_lose (H : Setup S Ω sA sB) (x : Fin 4) (y : Fin 3) (a b : Fin 5) (hl : ¬ win x y a b) :
    (jointOp (Ac S sA x a) (Bc S sB y b) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  have hJ : (jointOp sA sB : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = Ω := by
    rw [← aliceOp_bobOp, ← mulVec_mulVec, suppB H, suppA H]
  unfold Ac Bc
  rw [jointOp_mul, jointOp_mul, ← mulVec_mulVec, hJ, ← mulVec_mulVec,
    perfect_zero S H.hS Ω H.hΩ x y a b hl, mulVec_zero]

theorem faithA (H : Setup S Ω sA sB) (Z : Matrix S.Alice S.Alice ℂ)
    (h : (aliceOp Z : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0) : Z * sA = 0 :=
  W59C2.faithful_A Ω sA H.hsA Z h
theorem faithB (H : Setup S Ω sA sB) (Z : Matrix S.Bob S.Bob ℂ)
    (h : (bobOp Z : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0) : Z * sB = 0 :=
  W59C2.faithful_B Ω sB H.hsB Z h

/-- Alice operators agreeing with the same Bob operator coincide. -/
theorem eqA_of_agr (H : Setup S Ω sA sB) {X X' : Matrix S.Alice S.Alice ℂ} {Y : Matrix S.Bob S.Bob ℂ}
    (h1 : Agr Ω X Y) (h2 : Agr Ω X' Y) (hX : X * sA = X) (hX' : X' * sA = X') : X = X' := by
  have : (aliceOp (X - X') : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
    rw [aliceOp_sub, sub_mulVec, h1, h2, sub_self]
  have h := faithA H _ this
  rw [Matrix.sub_mul, hX, hX'] at h
  exact sub_eq_zero.mp h

theorem eqB_of_agr (H : Setup S Ω sA sB) {X : Matrix S.Alice S.Alice ℂ} {Y Y' : Matrix S.Bob S.Bob ℂ}
    (h1 : Agr Ω X Y) (h2 : Agr Ω X Y') (hY : Y * sB = Y) (hY' : Y' * sB = Y') : Y = Y' := by
  have : (bobOp (Y - Y') : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
    rw [bobOp_sub, sub_mulVec, ← h1, ← h2, sub_self]
  have h := faithB H _ this
  rw [Matrix.sub_mul, hY, hY'] at h
  exact sub_eq_zero.mp h

theorem agr_mul {X X' : Matrix S.Alice S.Alice ℂ} {Y Y' : Matrix S.Bob S.Bob ℂ}
    (h1 : Agr Ω X Y) (h2 : Agr Ω X' Y') : Agr Ω (X * X') (Y' * Y) := by
  unfold Agr at *
  rw [aliceOp_mul, ← mulVec_mulVec, h2, mulVec_mulVec, jointOp_comm, ← mulVec_mulVec, h1,
    mulVec_mulVec, ← bobOp_mul]

theorem agr_add {X X' : Matrix S.Alice S.Alice ℂ} {Y Y' : Matrix S.Bob S.Bob ℂ}
    (h1 : Agr Ω X Y) (h2 : Agr Ω X' Y') : Agr Ω (X + X') (Y + Y') := by
  unfold Agr at *; rw [aliceOp_add, bobOp_add, add_mulVec, add_mulVec, h1, h2]

theorem agr_sub {X X' : Matrix S.Alice S.Alice ℂ} {Y Y' : Matrix S.Bob S.Bob ℂ}
    (h1 : Agr Ω X Y) (h2 : Agr Ω X' Y') : Agr Ω (X - X') (Y - Y') := by
  unfold Agr at *; rw [aliceOp_sub, bobOp_sub, sub_mulVec, sub_mulVec, h1, h2]

theorem aliceOp_smul' (c : ℂ) (X : Matrix S.Alice S.Alice ℂ) :
    (aliceOp (c • X) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) = c • aliceOp X := by
  unfold aliceOp; rw [smul_kronecker, smul_kronecker]
theorem bobOp_smul' (c : ℂ) (Y : Matrix S.Bob S.Bob ℂ) :
    (bobOp (c • Y) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) = c • bobOp Y := by
  unfold bobOp; rw [kronecker_smul, smul_kronecker]

theorem smul_mulVec'' {n : Type} [Fintype n] (c : ℂ) (M : Matrix n n ℂ) (v : n → ℂ) :
    (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem agr_smul (c : ℂ) {X : Matrix S.Alice S.Alice ℂ} {Y : Matrix S.Bob S.Bob ℂ}
    (h1 : Agr Ω X Y) : Agr Ω (c • X) (c • Y) := by
  unfold Agr at *; rw [aliceOp_smul', bobOp_smul', smul_mulVec'', smul_mulVec'', h1]

theorem agr_s (H : Setup S Ω sA sB) : Agr Ω sA sB := by
  unfold Agr; rw [suppA H, suppB H]

theorem Ac_compl (H : Setup S Ω sA sB) (x : Fin 4) (T : Finset (Fin 5)) :
    AS S sA x Tᶜ = sA - AS S sA x T := by
  unfold AS
  have h := Ac_sum H x
  rw [← Finset.sum_add_sum_compl T] at h
  exact eq_sub_of_add_eq' h
theorem Bc_compl (H : Setup S Ω sA sB) (y : Fin 3) (T : Finset (Fin 5)) :
    BS S sB y Tᶜ = sB - BS S sB y T := by
  unfold BS
  have h := Bc_sum H y
  rw [← Finset.sum_add_sum_compl T] at h
  exact eq_sub_of_add_eq' h

theorem AS_right (H : Setup S Ω sA sB) (x : Fin 4) (T : Finset (Fin 5)) : AS S sA x T * sA = AS S sA x T := by
  unfold AS; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun a _ => Ac_right H x a)
theorem AS_left (H : Setup S Ω sA sB) (x : Fin 4) (T : Finset (Fin 5)) : sA * AS S sA x T = AS S sA x T := by
  unfold AS; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => Ac_left H x a)
theorem BS_right (H : Setup S Ω sA sB) (y : Fin 3) (T : Finset (Fin 5)) : BS S sB y T * sB = BS S sB y T := by
  unfold BS; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun a _ => Bc_right H y a)
theorem BS_left (H : Setup S Ω sA sB) (y : Fin 3) (T : Finset (Fin 5)) : sB * BS S sB y T = BS S sB y T := by
  unfold BS; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun a _ => Bc_left H y a)

theorem aliceOp_sum' {α : Type} (T : Finset α) (f : α → Matrix S.Alice S.Alice ℂ) :
    (aliceOp (∑ a ∈ T, f a) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) = ∑ a ∈ T, aliceOp (f a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [aliceOp]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, aliceOp_add, ih]

theorem bobOp_sum' {α : Type} (T : Finset α) (f : α → Matrix S.Bob S.Bob ℂ) :
    (bobOp (∑ a ∈ T, f a) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) = ∑ a ∈ T, bobOp (f a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [bobOp]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bobOp_add, ih]

theorem sum_mulVec' {α n : Type} [Fintype n] (T : Finset α) (f : α → Matrix n n ℂ) (v : n → ℂ) :
    (∑ a ∈ T, f a) *ᵥ v = ∑ a ∈ T, f a *ᵥ v := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, ih]

/-- The joint vector `J(a,b) = (A_xa ⊗ B_yb) Ω`. -/
theorem agree (H : Setup S Ω sA sB) (x : Fin 4) (y : Fin 3) (T U : Finset (Fin 5))
    (hW : ∀ a b, win x y a b → (a ∈ T ↔ b ∈ U)) : Agr Ω (AS S sA x T) (BS S sB y U) := by
  unfold Agr
  set J : Fin 5 → Fin 5 → ((S.Alice × S.Bob) × ιE → ℂ) := fun a b =>
    (jointOp (Ac S sA x a) (Bc S sB y b) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω with hJ
  have hz : ∀ a b, ¬ win x y a b → J a b = 0 := fun a b hl => zero_of_lose H x y a b hl
  have hL : (aliceOp (AS S sA x T) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = ∑ a ∈ T, ∑ b ∈ U, J a b := by
    conv_lhs => rw [← suppB H, ← Bc_sum H y]
    rw [mulVec_mulVec, AS]
    rw [bobOp_sum' Finset.univ, aliceOp_sum']
    simp only [Finset.sum_mul, Finset.mul_sum, sum_mulVec', aliceOp_bobOp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a ha
    rw [← Finset.sum_add_sum_compl U, add_eq_left]
    apply Finset.sum_eq_zero; intro b hb
    apply hz; intro hw; exact (Finset.mem_compl.mp hb) ((hW a b hw).mp ha)
  have hR : (bobOp (BS S sB y U) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = ∑ a ∈ T, ∑ b ∈ U, J a b := by
    conv_lhs => rw [← suppA H, ← Ac_sum H x]
    rw [mulVec_mulVec, BS]
    rw [aliceOp_sum' Finset.univ, bobOp_sum']
    simp only [Finset.sum_mul, Finset.mul_sum, sum_mulVec', bobOp_aliceOp]
    rw [← Finset.sum_add_sum_compl T, add_eq_left]
    apply Finset.sum_eq_zero; intro a ha
    apply Finset.sum_eq_zero; intro b hb
    apply hz; intro hw; exact (Finset.mem_compl.mp ha) ((hW a b hw).mpr hb)
  rw [hL, hR]

end Basic

/-! ## Projections from agreement, and positivity -/

section Proj

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem jointOp_sums (H : Setup S Ω sA sB) (x : Fin 4) (y : Fin 3) (T U : Finset (Fin 5)) :
    (jointOp (AS S sA x T) (BS S sB y U) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω =
      ∑ a ∈ T, ∑ b ∈ U, (jointOp (Ac S sA x a) (Bc S sB y b) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω := by
  rw [← aliceOp_bobOp, AS, BS, aliceOp_sum', bobOp_sum']
  simp only [Finset.sum_mul, Finset.mul_sum, sum_mulVec', aliceOp_bobOp]
  exact Finset.sum_comm

theorem agree_projA (H : Setup S Ω sA sB) (x : Fin 4) (y : Fin 3) (T U : Finset (Fin 5))
    (hW : ∀ a b, win x y a b → (a ∈ T ↔ b ∈ U)) : AS S sA x T * AS S sA x T = AS S sA x T := by
  have hc := agree (ιE := ιE) (Ω := Ω) H x y Tᶜ Uᶜ (fun a b hw => by
    simp only [Finset.mem_compl]; exact not_congr (hW a b hw))
  have h0 : (aliceOp (AS S sA x T * AS S sA x Tᶜ) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
    rw [aliceOp_mul, ← mulVec_mulVec, hc, mulVec_mulVec, aliceOp_bobOp, jointOp_sums H]
    apply Finset.sum_eq_zero; intro a ha
    apply Finset.sum_eq_zero; intro b hb
    apply zero_of_lose H; intro hw
    exact (Finset.mem_compl.mp hb) ((hW a b hw).mp ha)
  have h := faithA H _ h0
  rw [Ac_compl H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, sA_idem H, AS_right H,
    Matrix.mul_assoc, AS_right H] at h
  exact (sub_eq_zero.mp h).symm

theorem agree_projB (H : Setup S Ω sA sB) (x : Fin 4) (y : Fin 3) (T U : Finset (Fin 5))
    (hW : ∀ a b, win x y a b → (a ∈ T ↔ b ∈ U)) : BS S sB y U * BS S sB y U = BS S sB y U := by
  have hc := agree (ιE := ιE) (Ω := Ω) H x y Tᶜ Uᶜ (fun a b hw => by
    simp only [Finset.mem_compl]; exact not_congr (hW a b hw))
  have h0 : (bobOp (BS S sB y U * BS S sB y Uᶜ) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
    rw [bobOp_mul, ← mulVec_mulVec, ← hc, mulVec_mulVec, bobOp_aliceOp, jointOp_sums H]
    apply Finset.sum_eq_zero; intro a ha
    apply Finset.sum_eq_zero; intro b hb
    apply zero_of_lose H; intro hw
    exact (Finset.mem_compl.mp ha) ((hW a b hw).mpr hb)
  have h := faithB H _ h0
  rw [Bc_compl H, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, sB_idem H, BS_right H,
    Matrix.mul_assoc, BS_right H] at h
  exact (sub_eq_zero.mp h).symm

end Proj

open scoped ComplexOrder MatrixOrder in
theorem sandwich {n : Type} [Fintype n] [DecidableEq n] (X Y Q : Matrix n n ℂ) (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (hQ : Qᴴ = Q) (h0 : Q * (X + Y) * Q = 0) : X * Q = 0 := by
  have h1 : (Q * X * Q).PosSemidef := by
    have := hX.conjTranspose_mul_mul_same Q; rwa [hQ] at this
  have h2 : (Q * Y * Q).PosSemidef := by
    have := hY.conjTranspose_mul_mul_same Q; rwa [hQ] at this
  have h3 : Q * X * Q = 0 := by
    apply psd_neg_zero _ h1
    have : -(Q * X * Q) = Q * Y * Q := by
      rw [neg_eq_iff_add_eq_zero, ← h0]; simp only [Matrix.mul_add, Matrix.add_mul]
    rw [this]; exact h2
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [star_eq_conjTranspose] at hK
  have h4 : (K * Q)ᴴ * (K * Q) = 0 := by
    rw [conjTranspose_mul, hQ]
    calc Q * Kᴴ * (K * Q) = Q * (Kᴴ * K) * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [← hK, h3]
  have h5 := conjTranspose_mul_self_eq_zero.mp h4
  rw [hK, Matrix.mul_assoc, h5, Matrix.mul_zero]

section Coarse

variable {n : Type} [Fintype n] [DecidableEq n]

open scoped ComplexOrder in
theorem coarse_out (E : Fin 5 → Matrix n n ℂ) (s : Matrix n n ℂ) (hpsd : ∀ a, (E a).PosSemidef)
    (hsum : ∑ a, E a = s) (hEs : ∀ a, E a * s = E a) (T : Finset (Fin 5))
    (hT : (∑ a ∈ T, E a) * (∑ a ∈ T, E a) = ∑ a ∈ T, E a) (hTH : (∑ a ∈ T, E a)ᴴ = ∑ a ∈ T, E a)
    (a : Fin 5) (ha : a ∉ T) : E a * (∑ a ∈ T, E a) = 0 := by
  set P := ∑ a ∈ T, E a with hP
  have hPs : P * s = P := by rw [hP, Finset.sum_mul]; exact Finset.sum_congr rfl (fun b _ => hEs b)
  have hc : s - P = E a + ∑ b ∈ Tᶜ.erase a, E b := by
    rw [← hsum, ← Finset.sum_add_sum_compl T, ← Finset.add_sum_erase _ _ (Finset.mem_compl.mpr ha)]
    abel
  apply sandwich (E a) (∑ b ∈ Tᶜ.erase a, E b) P (hpsd a)
    (Matrix.posSemidef_sum _ (fun b _ => hpsd b)) hTH
  rw [← hc, Matrix.mul_sub, hPs, hT, sub_self, Matrix.zero_mul]

open scoped ComplexOrder in
theorem coarse_in (E : Fin 5 → Matrix n n ℂ) (s : Matrix n n ℂ) (hpsd : ∀ a, (E a).PosSemidef)
    (hsum : ∑ a, E a = s) (hs : s * s = s) (hsH : sᴴ = s) (hEs : ∀ a, E a * s = E a)
    (hsE : ∀ a, s * E a = E a) (T : Finset (Fin 5))
    (hT : (∑ a ∈ T, E a) * (∑ a ∈ T, E a) = ∑ a ∈ T, E a) (hTH : (∑ a ∈ T, E a)ᴴ = ∑ a ∈ T, E a)
    (a : Fin 5) (ha : a ∈ T) : E a * (∑ a ∈ T, E a) = E a := by
  set P := ∑ a ∈ T, E a with hP
  have hPs : P * s = P := by rw [hP, Finset.sum_mul]; exact Finset.sum_congr rfl (fun b _ => hEs b)
  have hsP : s * P = P := by rw [hP, Finset.mul_sum]; exact Finset.sum_congr rfl (fun b _ => hsE b)
  have hc : P = E a + ∑ b ∈ T.erase a, E b := by
    rw [hP, ← Finset.add_sum_erase _ _ ha]
  have h := sandwich (E a) (∑ b ∈ T.erase a, E b) (s - P) (hpsd a)
    (Matrix.posSemidef_sum _ (fun b _ => hpsd b)) (by rw [conjTranspose_sub, hsH, hTH]) (by
      rw [← hc, Matrix.sub_mul, hsP, hT, sub_self, Matrix.zero_mul])
  rw [Matrix.mul_sub, hEs, sub_eq_zero] at h
  exact h.symm

end Coarse

/-! ## The concrete coarse structure -/

theorem winc (x : Fin 4) (y : Fin 3) (T U : Finset (Fin 5))
    (h : ∀ a b, rawZ x y a b ≠ 0 → (a ∈ T ↔ b ∈ U)) : ∀ a b, win x y a b → (a ∈ T ↔ b ∈ U) :=
  fun a b hw => h a b ((win_iff x y a b).mp hw)

section Struct

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem AS_herm (H : Setup S Ω sA sB) (x : Fin 4) (T : Finset (Fin 5)) : (AS S sA x T)ᴴ = AS S sA x T := by
  unfold AS; rw [conjTranspose_sum]; exact Finset.sum_congr rfl (fun a _ => Ac_herm H x a)
theorem BS_herm (H : Setup S Ω sA sB) (y : Fin 3) (T : Finset (Fin 5)) : (BS S sB y T)ᴴ = BS S sB y T := by
  unfold BS; rw [conjTranspose_sum]; exact Finset.sum_congr rfl (fun a _ => Bc_herm H y a)

theorem AS_mul (H : Setup S Ω sA sB) (x : Fin 4) (T U : Finset (Fin 5))
    (hU : AS S sA x U * AS S sA x U = AS S sA x U) :
    AS S sA x T * AS S sA x U = AS S sA x (T ∩ U) := by
  have hout := coarse_out (Ac S sA x) sA (Ac_psd H x) (Ac_sum H x) (Ac_right H x) U hU (AS_herm H x U)
  have hin := coarse_in (Ac S sA x) sA (Ac_psd H x) (Ac_sum H x) (sA_idem H) (sA_herm H) (Ac_right H x)
    (Ac_left H x) U hU (AS_herm H x U)
  unfold AS at *
  rw [Finset.sum_mul, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro a _
  split_ifs with h
  · exact hin a h
  · exact hout a h

theorem BS_mul (H : Setup S Ω sA sB) (y : Fin 3) (T U : Finset (Fin 5))
    (hU : BS S sB y U * BS S sB y U = BS S sB y U) :
    BS S sB y T * BS S sB y U = BS S sB y (T ∩ U) := by
  have hout := coarse_out (Bc S sB y) sB (Bc_psd H y) (Bc_sum H y) (Bc_right H y) U hU (BS_herm H y U)
  have hin := coarse_in (Bc S sB y) sB (Bc_psd H y) (Bc_sum H y) (sB_idem H) (sB_herm H) (Bc_right H y)
    (Bc_left H y) U hU (BS_herm H y U)
  unfold BS at *
  rw [Finset.sum_mul, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro a _
  split_ifs with h
  · exact hin a h
  · exact hout a h

/-- Intersections of projection coarse sums are projections. -/
theorem AS_inter_proj (H : Setup S Ω sA sB) (x : Fin 4) (T U : Finset (Fin 5))
    (hT : AS S sA x T * AS S sA x T = AS S sA x T) (hU : AS S sA x U * AS S sA x U = AS S sA x U) :
    AS S sA x (T ∩ U) * AS S sA x (T ∩ U) = AS S sA x (T ∩ U) := by
  rw [← AS_mul H x T U hU]
  have hc : AS S sA x U * AS S sA x T = AS S sA x T * AS S sA x U := by
    rw [AS_mul H x U T hT, AS_mul H x T U hU, Finset.inter_comm]
  calc AS S sA x T * AS S sA x U * (AS S sA x T * AS S sA x U)
      = AS S sA x T * (AS S sA x U * AS S sA x T) * AS S sA x U := by simp only [Matrix.mul_assoc]
    _ = AS S sA x T * AS S sA x U := by
        rw [hc]; simp only [← Matrix.mul_assoc]; rw [hT, Matrix.mul_assoc, hU]

theorem BS_inter_proj (H : Setup S Ω sA sB) (y : Fin 3) (T U : Finset (Fin 5))
    (hT : BS S sB y T * BS S sB y T = BS S sB y T) (hU : BS S sB y U * BS S sB y U = BS S sB y U) :
    BS S sB y (T ∩ U) * BS S sB y (T ∩ U) = BS S sB y (T ∩ U) := by
  rw [← BS_mul H y T U hU]
  have hc : BS S sB y U * BS S sB y T = BS S sB y T * BS S sB y U := by
    rw [BS_mul H y U T hT, BS_mul H y T U hU, Finset.inter_comm]
  calc BS S sB y T * BS S sB y U * (BS S sB y T * BS S sB y U)
      = BS S sB y T * (BS S sB y U * BS S sB y T) * BS S sB y U := by simp only [Matrix.mul_assoc]
    _ = BS S sB y T * BS S sB y U := by
        rw [hc]; simp only [← Matrix.mul_assoc]; rw [hT, Matrix.mul_assoc, hU]

theorem AS_compl_proj (H : Setup S Ω sA sB) (x : Fin 4) (T : Finset (Fin 5))
    (hT : AS S sA x T * AS S sA x T = AS S sA x T) : AS S sA x Tᶜ * AS S sA x Tᶜ = AS S sA x Tᶜ := by
  rw [Ac_compl H]
  simp only [Matrix.sub_mul, Matrix.mul_sub, sA_idem H, AS_left H, AS_right H, hT]; abel

theorem BS_compl_proj (H : Setup S Ω sA sB) (y : Fin 3) (T : Finset (Fin 5))
    (hT : BS S sB y T * BS S sB y T = BS S sB y T) : BS S sB y Tᶜ * BS S sB y Tᶜ = BS S sB y Tᶜ := by
  rw [Bc_compl H]
  simp only [Matrix.sub_mul, Matrix.mul_sub, sB_idem H, BS_left H, BS_right H, hT]; abel

theorem AS_single (x : Fin 4) (a : Fin 5) : AS S sA x {a} = Ac S sA x a := by simp [AS]
theorem BS_single (y : Fin 3) (b : Fin 5) : BS S sB y {b} = Bc S sB y b := by simp [BS]

/-- A PVM: all effects are orthogonal projections, if all singletons are projections. -/
theorem pvmA (H : Setup S Ω sA sB) (x : Fin 4) (hs : ∀ a, AS S sA x {a} * AS S sA x {a} = AS S sA x {a})
    (a b : Fin 5) : Ac S sA x a * Ac S sA x b = if a = b then Ac S sA x a else 0 := by
  rw [← AS_single x b, ← AS_single (S := S) (sA := sA) x a, AS_mul H x {a} {b} (hs b)]
  split_ifs with h
  · subst h; simp [AS_single]
  · have : ({a} : Finset (Fin 5)) ∩ {b} = ∅ := by
      ext t; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, rfl⟩; exact h rfl
    rw [this]; simp [AS]

theorem pvmB (H : Setup S Ω sA sB) (y : Fin 3) (hs : ∀ b, BS S sB y {b} * BS S sB y {b} = BS S sB y {b})
    (a b : Fin 5) : Bc S sB y a * Bc S sB y b = if a = b then Bc S sB y a else 0 := by
  rw [← BS_single y b, ← BS_single (S := S) (sB := sB) y a, BS_mul H y {a} {b} (hs b)]
  split_ifs with h
  · subst h; simp [BS_single]
  · have : ({a} : Finset (Fin 5)) ∩ {b} = ∅ := by
      ext t; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, rfl⟩; exact h rfl
    rw [this]; simp [BS]

end Struct

/-! ## Concrete facts -/

section Concrete

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem pA (H : Setup S Ω sA sB) (x : Fin 4) (y : Fin 3) (T U : Finset (Fin 5))
    (h : ∀ a b, rawZ x y a b ≠ 0 → (a ∈ T ↔ b ∈ U)) : AS S sA x T * AS S sA x T = AS S sA x T :=
  agree_projA (ιE := ιE) (Ω := Ω) H x y T U (winc x y T U h)

theorem pB (H : Setup S Ω sA sB) (x : Fin 4) (y : Fin 3) (T U : Finset (Fin 5))
    (h : ∀ a b, rawZ x y a b ≠ 0 → (a ∈ T ↔ b ∈ U)) : BS S sB y U * BS S sB y U = BS S sB y U :=
  agree_projB (ιE := ιE) (Ω := Ω) H x y T U (winc x y T U h)

theorem ag (H : Setup S Ω sA sB) (x : Fin 4) (y : Fin 3) (T U : Finset (Fin 5))
    (h : ∀ a b, rawZ x y a b ≠ 0 → (a ∈ T ↔ b ∈ U)) : Agr Ω (AS S sA x T) (BS S sB y U) :=
  agree H x y T U (winc x y T U h)

theorem interA (H : Setup S Ω sA sB) (x : Fin 4) (T U V : Finset (Fin 5)) (hV : T ∩ U = V)
    (hT : AS S sA x T * AS S sA x T = AS S sA x T) (hU : AS S sA x U * AS S sA x U = AS S sA x U) :
    AS S sA x V * AS S sA x V = AS S sA x V := by
  rw [← hV]; exact AS_inter_proj H x T U hT hU

theorem interB (H : Setup S Ω sA sB) (y : Fin 3) (T U V : Finset (Fin 5)) (hV : T ∩ U = V)
    (hT : BS S sB y T * BS S sB y T = BS S sB y T) (hU : BS S sB y U * BS S sB y U = BS S sB y U) :
    BS S sB y V * BS S sB y V = BS S sB y V := by
  rw [← hV]; exact BS_inter_proj H y T U hT hU

theorem pvm0 (H : Setup S Ω sA sB) (a b : Fin 5) :
    Ac S sA 0 a * Ac S sA 0 b = if a = b then Ac S sA 0 a else 0 := by
  have p01 := pA H 0 0 {0, 1} {0, 1} (by decide)
  have p23 := pA H 0 0 {2, 3} {2, 3} (by decide)
  have p4 := pA H 0 0 {4} {4} (by decide)
  have p12 := pA H 0 1 {1, 2} {0, 1} (by decide)
  have p02 := pA H 0 2 {0, 2} {0, 4} (by decide)
  have p12c := AS_compl_proj H 0 _ p12
  apply pvmA H 0
  intro a; fin_cases a
  · exact interA H 0 _ _ _ (by decide) p01 p02
  · exact interA H 0 _ _ _ (by decide) p01 p12
  · exact interA H 0 _ _ _ (by decide) p12 p02
  · exact interA H 0 _ _ _ (by decide) p23 p12c
  · exact p4

theorem pvm1 (H : Setup S Ω sA sB) (a b : Fin 5) :
    Ac S sA 1 a * Ac S sA 1 b = if a = b then Ac S sA 1 a else 0 := by
  have p0 := pA H 1 0 {0} {4} (by decide)
  have p12 := pA H 1 0 {1, 2} {0, 2} (by decide)
  have p34 := pA H 1 0 {3, 4} {1, 3} (by decide)
  have p14 := pA H 1 1 {1, 4} {1, 4} (by decide)
  have p24 := pA H 1 2 {2, 4} {0, 1} (by decide)
  have p14c := AS_compl_proj H 1 _ p14
  apply pvmA H 1
  intro a; fin_cases a
  · exact p0
  · exact interA H 1 _ _ _ (by decide) p12 p14
  · exact interA H 1 _ _ _ (by decide) p12 p24
  · exact interA H 1 _ _ _ (by decide) p34 p14c
  · exact interA H 1 _ _ _ (by decide) p34 p14

theorem pvmQ (H : Setup S Ω sA sB) (a b : Fin 5) :
    Bc S sB 0 a * Bc S sB 0 b = if a = b then Bc S sB 0 a else 0 := by
  have p4 := pB H 0 0 {4} {4} (by decide)
  have p01 := pB H 0 0 {0, 1} {0, 1} (by decide)
  have p23 := pB H 0 0 {2, 3} {2, 3} (by decide)
  have p02 := pB H 1 0 {1, 2} {0, 2} (by decide)
  have p13 := pB H 1 0 {3, 4} {1, 3} (by decide)
  apply pvmB H 0
  intro a; fin_cases a
  · exact interB H 0 _ _ _ (by decide) p01 p02
  · exact interB H 0 _ _ _ (by decide) p01 p13
  · exact interB H 0 _ _ _ (by decide) p23 p02
  · exact interB H 0 _ _ _ (by decide) p23 p13
  · exact p4

/-- The five matching projections (C.1). -/
def PP (S : SelfTestG5.QPR.Strategy G5) (sA : Matrix S.Alice S.Alice ℂ) : Fin 5 → Matrix S.Alice S.Alice ℂ
  | 0 => AS S sA 0 {0, 1} * AS S sA 1 {1, 2}
  | 1 => AS S sA 0 {0, 1} * AS S sA 1 {3, 4}
  | 2 => AS S sA 0 {2, 3} * AS S sA 1 {1, 2}
  | 3 => AS S sA 0 {2, 3} * AS S sA 1 {3, 4}
  | 4 => Ac S sA 0 4

theorem BS_eq_single (y : Fin 3) (T U : Finset (Fin 5)) (V : Fin 5) (h : T ∩ U = {V}) :
    BS S sB y (T ∩ U) = Bc S sB y V := by rw [h, BS_single]

theorem agrP (H : Setup S Ω sA sB) (i : Fin 5) : Agr Ω (PP S sA i) (Bc S sB 0 i) := by
  have p01 := pB H 0 0 {0, 1} {0, 1} (by decide)
  have p23 := pB H 0 0 {2, 3} {2, 3} (by decide)
  have p02 := pB H 1 0 {1, 2} {0, 2} (by decide)
  have p13 := pB H 1 0 {3, 4} {1, 3} (by decide)
  fin_cases i
  · have h := agr_mul (ag H 0 0 {0, 1} {0, 1} (by decide)) (ag H 1 0 {1, 2} {0, 2} (by decide))
    rw [BS_mul H 0 _ _ p01, BS_eq_single 0 _ _ 0 (by decide)] at h; exact h
  · have h := agr_mul (ag H 0 0 {0, 1} {0, 1} (by decide)) (ag H 1 0 {3, 4} {1, 3} (by decide))
    rw [BS_mul H 0 _ _ p01, BS_eq_single 0 _ _ 1 (by decide)] at h; exact h
  · have h := agr_mul (ag H 0 0 {2, 3} {2, 3} (by decide)) (ag H 1 0 {1, 2} {0, 2} (by decide))
    rw [BS_mul H 0 _ _ p23, BS_eq_single 0 _ _ 2 (by decide)] at h; exact h
  · have h := agr_mul (ag H 0 0 {2, 3} {2, 3} (by decide)) (ag H 1 0 {3, 4} {1, 3} (by decide))
    rw [BS_mul H 0 _ _ p23, BS_eq_single 0 _ _ 3 (by decide)] at h; exact h
  · have h := ag H 0 0 {4} {4} (by decide)
    rw [AS_single, BS_single] at h; exact h

theorem PP_right (H : Setup S Ω sA sB) (i : Fin 5) : PP S sA i * sA = PP S sA i := by
  fin_cases i <;> simp only [PP, Matrix.mul_assoc, AS_right H, Ac_right H] <;> rfl

theorem PP_left (H : Setup S Ω sA sB) (i : Fin 5) : sA * PP S sA i = PP S sA i := by
  fin_cases i <;> simp only [PP, ← Matrix.mul_assoc, AS_left H, Ac_left H] <;> rfl

theorem agr_zero : Agr Ω (0 : Matrix S.Alice S.Alice ℂ) (0 : Matrix S.Bob S.Bob ℂ) := by
  unfold Agr; simp [aliceOp, bobOp]

theorem PP_mul (H : Setup S Ω sA sB) (i j : Fin 5) :
    PP S sA i * PP S sA j = if i = j then PP S sA i else 0 := by
  have h := agr_mul (agrP H i) (agrP H j)
  rw [pvmQ H j i] at h
  have hr : PP S sA i * PP S sA j * sA = PP S sA i * PP S sA j := by rw [Matrix.mul_assoc, PP_right H]
  split_ifs with hij
  · subst hij; simp only [if_true] at h
    exact eqA_of_agr H h (agrP H i) hr (PP_right H i)
  · rw [if_neg (Ne.symm hij)] at h
    exact eqA_of_agr H h agr_zero hr (by simp)

theorem PP_sum (H : Setup S Ω sA sB) : ∑ i, PP S sA i = sA := by
  have h : Agr Ω (∑ i, PP S sA i) (∑ i, Bc S sB 0 i) := by
    unfold Agr; rw [aliceOp_sum', bobOp_sum', sum_mulVec', sum_mulVec']
    exact Finset.sum_congr rfl (fun i _ => agrP H i)
  rw [Bc_sum H] at h
  exact eqA_of_agr H h (agr_s H) (by rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => PP_right H i))
    (sA_idem H)

theorem PP_herm (H : Setup S Ω sA sB) (i : Fin 5) : (PP S sA i)ᴴ = PP S sA i := by
  have h := PP_mul H i i
  simp only [if_true] at h
  -- `P = P P = P†`-free argument: P agrees with the Hermitian `Q_i`
  have hQ : (Bc S sB 0 i)ᴴ = Bc S sB 0 i := Bc_herm H 0 i
  fin_cases i
  · show (AS S sA 0 {0, 1} * AS S sA 1 {1, 2})ᴴ = _
    have hc : AS S sA 1 {1, 2} * AS S sA 0 {0, 1} = AS S sA 0 {0, 1} * AS S sA 1 {1, 2} := by
      have h1 := agr_mul (ag H 1 0 {1, 2} {0, 2} (by decide)) (ag H 0 0 {0, 1} {0, 1} (by decide))
      rw [BS_mul H 0 _ _ (pB H 1 0 {1, 2} {0, 2} (by decide)), BS_eq_single 0 _ _ 0 (by decide)] at h1
      exact eqA_of_agr H h1 (agrP H 0) (by rw [Matrix.mul_assoc, AS_right H]) (PP_right H 0)
    rw [conjTranspose_mul, AS_herm H, AS_herm H, hc]; rfl
  · show (AS S sA 0 {0, 1} * AS S sA 1 {3, 4})ᴴ = _
    have hc : AS S sA 1 {3, 4} * AS S sA 0 {0, 1} = AS S sA 0 {0, 1} * AS S sA 1 {3, 4} := by
      have h1 := agr_mul (ag H 1 0 {3, 4} {1, 3} (by decide)) (ag H 0 0 {0, 1} {0, 1} (by decide))
      rw [BS_mul H 0 _ _ (pB H 1 0 {3, 4} {1, 3} (by decide)), BS_eq_single 0 _ _ 1 (by decide)] at h1
      exact eqA_of_agr H h1 (agrP H 1) (by rw [Matrix.mul_assoc, AS_right H]) (PP_right H 1)
    rw [conjTranspose_mul, AS_herm H, AS_herm H, hc]; rfl
  · show (AS S sA 0 {2, 3} * AS S sA 1 {1, 2})ᴴ = _
    have hc : AS S sA 1 {1, 2} * AS S sA 0 {2, 3} = AS S sA 0 {2, 3} * AS S sA 1 {1, 2} := by
      have h1 := agr_mul (ag H 1 0 {1, 2} {0, 2} (by decide)) (ag H 0 0 {2, 3} {2, 3} (by decide))
      rw [BS_mul H 0 _ _ (pB H 1 0 {1, 2} {0, 2} (by decide)), BS_eq_single 0 _ _ 2 (by decide)] at h1
      exact eqA_of_agr H h1 (agrP H 2) (by rw [Matrix.mul_assoc, AS_right H]) (PP_right H 2)
    rw [conjTranspose_mul, AS_herm H, AS_herm H, hc]; rfl
  · show (AS S sA 0 {2, 3} * AS S sA 1 {3, 4})ᴴ = _
    have hc : AS S sA 1 {3, 4} * AS S sA 0 {2, 3} = AS S sA 0 {2, 3} * AS S sA 1 {3, 4} := by
      have h1 := agr_mul (ag H 1 0 {3, 4} {1, 3} (by decide)) (ag H 0 0 {2, 3} {2, 3} (by decide))
      rw [BS_mul H 0 _ _ (pB H 1 0 {3, 4} {1, 3} (by decide)), BS_eq_single 0 _ _ 3 (by decide)] at h1
      exact eqA_of_agr H h1 (agrP H 3) (by rw [Matrix.mul_assoc, AS_right H]) (PP_right H 3)
    rw [conjTranspose_mul, AS_herm H, AS_herm H, hc]; rfl
  · exact Ac_herm H 0 4

end Concrete

/-! ## Pair sums and the reflections -/

section Pairs

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem BS_pair (y : Fin 3) (i j : Fin 5) (h : i ≠ j) : BS S sB y {i, j} = Bc S sB y i + Bc S sB y j := by
  simp [BS, Finset.sum_pair h]
theorem AS_pair (x : Fin 4) (i j : Fin 5) (h : i ≠ j) : AS S sA x {i, j} = Ac S sA x i + Ac S sA x j := by
  simp [AS, Finset.sum_pair h]

theorem agrPP2 (H : Setup S Ω sA sB) (i j : Fin 5) :
    Agr Ω (PP S sA i + PP S sA j) (Bc S sB 0 i + Bc S sB 0 j) := agr_add (agrP H i) (agrP H j)

theorem PP2_right (H : Setup S Ω sA sB) (i j : Fin 5) : (PP S sA i + PP S sA j) * sA = PP S sA i + PP S sA j := by
  rw [Matrix.add_mul, PP_right H, PP_right H]

/-- The pair sums (C.2) that we use. -/
theorem pair_sum (H : Setup S Ω sA sB) (x : Fin 4) (y0 : Fin 3) (a1 a2 i j : Fin 5) (hy : y0 = 0)
    (ha : a1 ≠ a2) (hij : i ≠ j)
    (hw : ∀ a b, rawZ x 0 a b ≠ 0 → (a ∈ ({a1, a2} : Finset (Fin 5)) ↔ b ∈ ({i, j} : Finset (Fin 5)))) :
    Ac S sA x a1 + Ac S sA x a2 = PP S sA i + PP S sA j := by
  have h := ag H x 0 {a1, a2} {i, j} hw
  rw [AS_pair x a1 a2 ha, BS_pair 0 i j hij] at h
  exact eqA_of_agr H h (agrPP2 H i j) (by rw [Matrix.add_mul, Ac_right H, Ac_right H]) (PP2_right H i j)

theorem e0a (H : Setup S Ω sA sB) : Ac S sA 0 0 + Ac S sA 0 1 = PP S sA 0 + PP S sA 1 :=
  pair_sum H 0 0 0 1 0 1 rfl (by decide) (by decide) (by decide)
theorem e0b (H : Setup S Ω sA sB) : Ac S sA 0 2 + Ac S sA 0 3 = PP S sA 2 + PP S sA 3 :=
  pair_sum H 0 0 2 3 2 3 rfl (by decide) (by decide) (by decide)
theorem e1a (H : Setup S Ω sA sB) : Ac S sA 1 1 + Ac S sA 1 2 = PP S sA 0 + PP S sA 2 :=
  pair_sum H 1 0 1 2 0 2 rfl (by decide) (by decide) (by decide)
theorem e1b (H : Setup S Ω sA sB) : Ac S sA 1 3 + Ac S sA 1 4 = PP S sA 1 + PP S sA 3 :=
  pair_sum H 1 0 3 4 1 3 rfl (by decide) (by decide) (by decide)
theorem e2a (H : Setup S Ω sA sB) : Ac S sA 2 0 + Ac S sA 2 1 = PP S sA 1 + PP S sA 2 :=
  pair_sum H 2 0 0 1 1 2 rfl (by decide) (by decide) (by decide)
theorem e3a (H : Setup S Ω sA sB) : Ac S sA 3 0 + Ac S sA 3 1 = PP S sA 0 + PP S sA 3 :=
  pair_sum H 3 0 0 1 0 3 rfl (by decide) (by decide) (by decide)
theorem e10 (H : Setup S Ω sA sB) : Ac S sA 1 0 = PP S sA 4 := by
  have h := ag H 1 0 {0} {4} (by decide)
  rw [AS_single, BS_single] at h
  exact eqA_of_agr H h (agrP H 4) (Ac_right H 1 0) (PP_right H 4)

/-- Linear combinations of a PVM's effects. -/
def L (S : SelfTestG5.QPR.Strategy G5) (sA : Matrix S.Alice S.Alice ℂ) (x : Fin 4) (c : Fin 5 → ℂ) :
    Matrix S.Alice S.Alice ℂ := ∑ a, c a • Ac S sA x a

theorem L_mul (x : Fin 4) (hp : ∀ a b, Ac S sA x a * Ac S sA x b = if a = b then Ac S sA x a else 0)
    (c d : Fin 5 → ℂ) : L S sA x c * L S sA x d = L S sA x (fun a => c a * d a) := by
  unfold L
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hp, smul_ite,
    smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
  apply Finset.sum_congr rfl; intro a _; rw [mul_comm]

theorem L_add (x : Fin 4) (c d : Fin 5 → ℂ) : L S sA x c + L S sA x d = L S sA x (c + d) := by
  unfold L; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
  rw [Pi.add_apply, add_smul]

theorem L_sub (x : Fin 4) (c d : Fin 5 → ℂ) : L S sA x c - L S sA x d = L S sA x (c - d) := by
  unfold L; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _
  rw [Pi.sub_apply, sub_smul]

theorem L_smul (x : Fin 4) (k : ℂ) (c : Fin 5 → ℂ) : k • L S sA x c = L S sA x (k • c) := by
  unfold L; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro a _
  rw [Pi.smul_apply, smul_smul, smul_eq_mul]

theorem L_ext (x : Fin 4) (c d : Fin 5 → ℂ) (h : c = d) : L S sA x c = L S sA x d := by rw [h]

theorem L_single (x : Fin 4) (a : Fin 5) : Ac S sA x a = L S sA x (Pi.single a 1) := by
  unfold L; rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem L_sA (H : Setup S Ω sA sB) (x : Fin 4) : sA = L S sA x (fun _ => 1) := by
  unfold L; simp [Ac_sum H]

theorem L_right (H : Setup S Ω sA sB) (x : Fin 4) (c : Fin 5 → ℂ) : L S sA x c * sA = L S sA x c := by
  unfold L; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
  rw [Matrix.smul_mul, Ac_right H]

theorem L_left (H : Setup S Ω sA sB) (x : Fin 4) (c : Fin 5 → ℂ) : sA * L S sA x c = L S sA x c := by
  unfold L; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
  rw [Matrix.mul_smul, Ac_left H]

end Pairs

/-! ## Abstract ring lemmas for (C.6)–(C.7) -/

theorem star_of {R : Type} [Ring R] (Hh X Y Z P12 P03 : R) (hsum : P12 + P03 = Hh) (hZ : P03 - P12 = Z)
    (hHX : Hh * X = X) (h4 : P12 * (X - Y) = 0) (h5 : P03 * (X + Y) = 0) : X = -(Z * Y) := by
  have : Hh * X + Z * Y = 0 := by
    rw [← hsum, ← hZ]
    have e : (P12 + P03) * X + (P03 - P12) * Y = P12 * (X - Y) + P03 * (X + Y) := by noncomm_ring
    rw [e, h4, h5, add_zero]
  rw [hHX] at this
  exact eq_neg_of_add_eq_zero_left this

theorem crux {R : Type} [Ring R] (Hh r s r' s' Z1 Z2 : R) (hHr : Hh * r = r) (hrH : r * Hh = r)
    (hHs : Hh * s = s) (hsH : s * Hh = s) (hZ1H : Z1 * Hh = Z1) (hHZ1 : Hh * Z1 = Z1)
    (hZ2H : Z2 * Hh = Z2) (hHZ2 : Hh * Z2 = Z2)
    (hr2 : r * r = Hh) (hs2 : s * s = Hh) (hZ12 : Z1 * Z1 = Hh) (hZ22 : Z2 * Z2 = Hh)
    (hZc : Z1 * Z2 = Z2 * Z1) (hrs : r * s = s * r) (hr's' : r' * s' = s' * r')
    (hr' : r' = Z1 * r) (hs' : s' = Z2 * s) (hstar : r * s = -(Z1 * Z2 * (r' * s'))) :
    r * Z2 = -(Z2 * r) ∧ s * Z1 = -(Z1 * s) := by
  have h1 : r * s = -(Z2 * r * Z2 * s) := by
    rw [hstar, hr', hs']
    congr 1
    calc Z1 * Z2 * (Z1 * r * (Z2 * s)) = (Z1 * Z2) * Z1 * r * Z2 * s := by simp only [mul_assoc]
      _ = (Z2 * Z1) * Z1 * r * Z2 * s := by rw [hZc]
      _ = Z2 * (Z1 * Z1) * r * Z2 * s := by simp only [mul_assoc]
      _ = Z2 * r * Z2 * s := by rw [hZ12, mul_assoc Z2 Hh, hHr]
  have h2 : r = -(Z2 * r * Z2) := by
    have e := congrArg (· * s) h1
    try simp only at e
    rw [mul_assoc r s s, hs2, hrH, neg_mul, mul_assoc (Z2 * r * Z2) s s, hs2, mul_assoc (Z2 * r) Z2 Hh,
      hZ2H] at e
    exact e
  have ha : r * Z2 = -(Z2 * r) := by
    have e := congrArg (Z2 * ·) h2
    try simp only at e
    rw [mul_neg, ← mul_assoc Z2 (Z2 * r) Z2, ← mul_assoc Z2 Z2 r, hZ22, hHr] at e
    rw [e, neg_neg]
  refine ⟨ha, ?_⟩
  -- from `[r', s'] = 0`
  have h3 : -(Z1 * Z2 * r * s) = Z2 * s * Z1 * r := by
    have e := hr's'
    rw [hr', hs'] at e
    calc -(Z1 * Z2 * r * s) = Z1 * (-(Z2 * r)) * s := by noncomm_ring
      _ = Z1 * (r * Z2) * s := by rw [ha]
      _ = Z1 * r * (Z2 * s) := by simp only [mul_assoc]
      _ = Z2 * s * (Z1 * r) := e
      _ = Z2 * s * Z1 * r := by simp only [mul_assoc]
  have h4 : -(Z1 * r * s) = s * Z1 * r := by
    have e := congrArg (Z2 * ·) h3
    try simp only at e
    have l : Z2 * -(Z1 * Z2 * r * s) = -(Z1 * r * s) := by
      calc Z2 * -(Z1 * Z2 * r * s) = -((Z2 * Z1) * Z2 * r * s) := by noncomm_ring
        _ = -((Z1 * Z2) * Z2 * r * s) := by rw [hZc]
        _ = -(Z1 * (Z2 * Z2) * r * s) := by simp only [mul_assoc]
        _ = -(Z1 * r * s) := by rw [hZ22, mul_assoc Z1 Hh, hHr]
    have rr : Z2 * (Z2 * s * Z1 * r) = s * Z1 * r := by
      calc Z2 * (Z2 * s * Z1 * r) = (Z2 * Z2) * s * Z1 * r := by simp only [mul_assoc]
        _ = s * Z1 * r := by rw [hZ22, hHs]
    rw [l, rr] at e
    exact e
  have h5 : -(Z1 * s) = s * Z1 := by
    have e := congrArg (· * r) h4
    try simp only at e
    have l : -(Z1 * r * s) * r = -(Z1 * s) := by
      calc -(Z1 * r * s) * r = -(Z1 * (r * s) * r) := by noncomm_ring
        _ = -(Z1 * (s * r) * r) := by rw [hrs]
        _ = -(Z1 * s * (r * r)) := by simp only [mul_assoc]
        _ = -(Z1 * s) := by rw [hr2, mul_assoc Z1 s Hh, hsH]
    have rr : s * Z1 * r * r = s * Z1 := by
      rw [mul_assoc (s * Z1) r r, hr2, mul_assoc s Z1 Hh, hZ1H]
    rw [l, rr] at e
    exact e
  rw [← h5]

/-! ## The reflections -/

def vH : Fin 5 → ℂ := ![1, 1, 1, 1, 0]
def vr : Fin 5 → ℂ := ![-1, 1, 1, -1, 0]
def vrp : Fin 5 → ℂ := ![-1, 1, -1, 1, 0]
def vZ1 : Fin 5 → ℂ := ![1, 1, -1, -1, 0]
def wH : Fin 5 → ℂ := ![0, 1, 1, 1, 1]
def ws : Fin 5 → ℂ := ![0, -1, 1, 1, -1]
def wsp : Fin 5 → ℂ := ![0, -1, 1, -1, 1]
def wZ2 : Fin 5 → ℂ := ![0, 1, 1, -1, -1]

theorem coeff_mul (c d e : Fin 5 → ℂ) (h : ∀ a, c a * d a = e a) : (fun a => c a * d a) = e := funext h

section Refl

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem L0m (H : Setup S Ω sA sB) (c d e : Fin 5 → ℂ) (h : ∀ a, c a * d a = e a) :
    L S sA 0 c * L S sA 0 d = L S sA 0 e := by rw [L_mul 0 (pvm0 H), coeff_mul c d e h]
theorem L1m (H : Setup S Ω sA sB) (c d e : Fin 5 → ℂ) (h : ∀ a, c a * d a = e a) :
    L S sA 1 c * L S sA 1 d = L S sA 1 e := by rw [L_mul 1 (pvm1 H), coeff_mul c d e h]

theorem AS_L (x : Fin 4) (T : Finset (Fin 5)) : AS S sA x T = L S sA x (fun a => if a ∈ T then 1 else 0) := by
  unfold AS L
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem Hh_eq (H : Setup S Ω sA sB) : L S sA 0 vH = PP S sA 0 + PP S sA 1 + PP S sA 2 + PP S sA 3 := by
  rw [add_assoc, ← e0a H, ← e0b H]
  simp only [L_single, L_add]; apply L_ext; funext a; fin_cases a <;> simp [vH, Pi.single_apply]

theorem Hh_eq1 (H : Setup S Ω sA sB) : L S sA 1 wH = PP S sA 0 + PP S sA 1 + PP S sA 2 + PP S sA 3 := by
  have : PP S sA 0 + PP S sA 1 + PP S sA 2 + PP S sA 3 = (PP S sA 0 + PP S sA 2) + (PP S sA 1 + PP S sA 3) := by
    abel
  rw [this, ← e1a H, ← e1b H]
  simp only [L_single, L_add]; apply L_ext; funext a; fin_cases a <;> simp [wH, Pi.single_apply]

theorem Z1_eq (H : Setup S Ω sA sB) : L S sA 0 vZ1 = PP S sA 0 + PP S sA 1 - (PP S sA 2 + PP S sA 3) := by
  rw [← e0a H, ← e0b H]
  simp only [L_single, L_add, L_sub]; apply L_ext; funext a; fin_cases a <;> simp [vZ1, Pi.single_apply]

theorem Z2_eq (H : Setup S Ω sA sB) : L S sA 1 wZ2 = PP S sA 0 + PP S sA 2 - (PP S sA 1 + PP S sA 3) := by
  rw [← e1a H, ← e1b H]
  simp only [L_single, L_add, L_sub]; apply L_ext; funext a; fin_cases a <;> simp [wZ2, Pi.single_apply]

theorem PP4_L0 : PP S sA 4 = L S sA 0 (Pi.single 4 1) := L_single 0 4
theorem PP4_L1 (H : Setup S Ω sA sB) : PP S sA 4 = L S sA 1 (Pi.single 0 1) := by rw [← e10 H, ← L_single]

end Refl

/-! ## Abstract identities for the commutations and (C.6) -/

theorem comm1 {R : Type} [Ring R] (F G sA P : R) (hFG : F * G = G * F) (hsF : sA * F = F) (hFs : F * sA = F)
    (hsG : sA * G = G) (hGs : G * sA = G) (hsP : sA * P = P) (hPs : P * sA = P) (hFP : F * P = 0)
    (hPF : P * F = 0) (hGP : G * P = P) (hPG : P * G = P) (hss : sA * sA = sA) (hPP : P * P = P) :
    (F + F - sA + P) * (G + G - sA - P) = (G + G - sA - P) * (F + F - sA + P) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, hFG, hsF, hFs, hsG, hGs, hsP, hPs, hFP, hPF, hGP, hPG,
    hss, hPP]
  abel

theorem comm2 {R : Type} [Ring R] (F G sA P : R) (hFG : F * G = G * F) (hsF : sA * F = F) (hFs : F * sA = F)
    (hsG : sA * G = G) (hGs : G * sA = G) (hsP : sA * P = P) (hPs : P * sA = P) (hFP : F * P = 0)
    (hPF : P * F = 0) (hGP : G * P = 0) (hPG : P * G = 0) (hss : sA * sA = sA) (hPP : P * P = P) :
    (sA - P - F - F) * (G + G - sA + P) = (G + G - sA + P) * (sA - P - F - F) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, hFG, hsF, hFs, hsG, hGs, hsP, hPs, hFP, hPF, hGP, hPG,
    hss, hPP]
  abel

theorem c1rel {R : Type} [Ring R] (F G sA P : R) (hsF : sA * F = F) (hFs : F * sA = F)
    (hsG : sA * G = G) (hGs : G * sA = G) (hsP : sA * P = P) (hPs : P * sA = P) (hFP : F * P = 0)
    (hPF : P * F = 0) (hGP : G * P = P) (hPG : P * G = P) (hss : sA * sA = sA) (hPP : P * P = P) :
    (sA - P) * (F * (sA - G) + (sA - F) * G) + (sA - P) * (F * (sA - G) + (sA - F) * G) =
      (sA - P) - (F + F - sA + P) * (G + G - sA - P) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, hsF, hFs, hsG, hGs, hsP, hPs, hFP, hPF,
    hGP, hPG, hss, hPP, zero_mul, mul_zero]
  abel

theorem c2rel {R : Type} [Ring R] (F G sA P : R) (hsF : sA * F = F) (hFs : F * sA = F)
    (hsG : sA * G = G) (hGs : G * sA = G) (hsP : sA * P = P) (hPs : P * sA = P) (hFP : F * P = 0)
    (hPF : P * F = 0) (hGP : G * P = 0) (hPG : P * G = 0) (hss : sA * sA = sA) (hPP : P * P = P) :
    (sA - P) * (F * G + (sA - F) * (sA - G)) + (sA - P) * (F * G + (sA - F) * (sA - G)) =
      (sA - P) - (sA - P - F - F) * (G + G - sA + P) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, hsF, hFs, hsG, hGs, hsP, hPs, hFP, hPF,
    hGP, hPG, hss, hPP, zero_mul, mul_zero]
  abel

section Crux

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem AS_compl' (H : Setup S Ω sA sB) (x : Fin 4) (T U : Finset (Fin 5)) (h : Tᶜ = U) :
    AS S sA x U = sA - AS S sA x T := by rw [← h, Ac_compl H]
theorem BS_compl' (H : Setup S Ω sA sB) (y : Fin 3) (T U : Finset (Fin 5)) (h : Tᶜ = U) :
    BS S sB y U = sB - BS S sB y T := by rw [← h, Bc_compl H]

theorem BS_union (y : Fin 3) (T U V : Finset (Fin 5)) (hd : Disjoint T U) (h : T ∪ U = V) :
    BS S sB y T + BS S sB y U = BS S sB y V := by
  rw [← h, BS, BS, BS, Finset.sum_union hd]

theorem BS_inter_eq (H : Setup S Ω sA sB) (y : Fin 3) (T U V : Finset (Fin 5))
    (hU : BS S sB y U * BS S sB y U = BS S sB y U) (h : T ∩ U = V) :
    BS S sB y T * BS S sB y U = BS S sB y V := by rw [BS_mul H y T U hU, h]

/-- The commutation `[F₁, G₁] = 0`. -/
theorem FG1 (H : Setup S Ω sA sB) :
    AS S sA 0 {1, 2} * AS S sA 1 {0, 2, 3} = AS S sA 1 {0, 2, 3} * AS S sA 0 {1, 2} := by
  have p01 := pB H 0 1 {1, 2} {0, 1} (by decide)
  have p023 := pB H 1 1 {0, 2, 3} {0, 2, 3} (by decide)
  have h1 := agr_mul (ag H 0 1 {1, 2} {0, 1} (by decide)) (ag H 1 1 {0, 2, 3} {0, 2, 3} (by decide))
  have h2 := agr_mul (ag H 1 1 {0, 2, 3} {0, 2, 3} (by decide)) (ag H 0 1 {1, 2} {0, 1} (by decide))
  rw [BS_inter_eq H 1 _ _ {0} p01 (by decide)] at h1
  rw [BS_inter_eq H 1 _ _ {0} p023 (by decide)] at h2
  exact eqA_of_agr H h1 h2 (by rw [Matrix.mul_assoc, AS_right H]) (by rw [Matrix.mul_assoc, AS_right H])

theorem FG2 (H : Setup S Ω sA sB) :
    AS S sA 0 {0, 2} * AS S sA 1 {2, 4} = AS S sA 1 {2, 4} * AS S sA 0 {0, 2} := by
  have p04 := pB H 0 2 {0, 2} {0, 4} (by decide)
  have p01 := pB H 1 2 {2, 4} {0, 1} (by decide)
  have h1 := agr_mul (ag H 0 2 {0, 2} {0, 4} (by decide)) (ag H 1 2 {2, 4} {0, 1} (by decide))
  have h2 := agr_mul (ag H 1 2 {2, 4} {0, 1} (by decide)) (ag H 0 2 {0, 2} {0, 4} (by decide))
  rw [BS_inter_eq H 2 _ _ {0} p04 (by decide)] at h1
  rw [BS_inter_eq H 2 _ _ {0} p01 (by decide)] at h2
  exact eqA_of_agr H h1 h2 (by rw [Matrix.mul_assoc, AS_right H]) (by rw [Matrix.mul_assoc, AS_right H])

/-- `C₁` and `C₂`. -/
def C1m (S : SelfTestG5.QPR.Strategy G5) (sA : Matrix S.Alice S.Alice ℂ) : Matrix S.Alice S.Alice ℂ :=
  AS S sA 0 {1, 2} * (sA - AS S sA 1 {0, 2, 3}) + (sA - AS S sA 0 {1, 2}) * AS S sA 1 {0, 2, 3}
def C2m (S : SelfTestG5.QPR.Strategy G5) (sA : Matrix S.Alice S.Alice ℂ) : Matrix S.Alice S.Alice ℂ :=
  AS S sA 0 {0, 2} * AS S sA 1 {2, 4} + (sA - AS S sA 0 {0, 2}) * (sA - AS S sA 1 {2, 4})

theorem agrC1 (H : Setup S Ω sA sB) : Agr Ω (C1m S sA) (BS S sB 1 {1, 2, 3}) := by
  have p01 := pB H 0 1 {1, 2} {0, 1} (by decide)
  have p234 : BS S sB 1 {2, 3, 4} * BS S sB 1 {2, 3, 4} = BS S sB 1 {2, 3, 4} := by
    rw [BS_compl' H 1 {0, 1} _ (by decide)]
    simp only [Matrix.sub_mul, Matrix.mul_sub, sB_idem H, BS_left H, BS_right H, p01]; abel
  have a1 := agr_mul (ag H 0 1 {1, 2} {0, 1} (by decide)) (ag H 1 1 {1, 4} {1, 4} (by decide))
  have a2 := agr_mul (ag H 0 1 {0, 3, 4} {2, 3, 4} (by decide)) (ag H 1 1 {0, 2, 3} {0, 2, 3} (by decide))
  rw [BS_inter_eq H 1 _ _ {1} p01 (by decide)] at a1
  rw [BS_inter_eq H 1 _ _ {2, 3} p234 (by decide)] at a2
  have := agr_add a1 a2
  rw [BS_union 1 _ _ {1, 2, 3} (by decide) (by decide), AS_compl' H 1 {0, 2, 3} {1, 4} (by decide),
    AS_compl' H 0 {1, 2} {0, 3, 4} (by decide)] at this
  exact this

theorem agrC2 (H : Setup S Ω sA sB) : Agr Ω (C2m S sA) (BS S sB 2 {0, 2, 3}) := by
  have p04 := pB H 0 2 {0, 2} {0, 4} (by decide)
  have p01 := pB H 1 2 {2, 4} {0, 1} (by decide)
  have p123 : BS S sB 2 {1, 2, 3} * BS S sB 2 {1, 2, 3} = BS S sB 2 {1, 2, 3} := by
    rw [BS_compl' H 2 {0, 4} _ (by decide)]
    simp only [Matrix.sub_mul, Matrix.mul_sub, sB_idem H, BS_left H, BS_right H, p04]; abel
  have a1 := agr_mul (ag H 0 2 {0, 2} {0, 4} (by decide)) (ag H 1 2 {2, 4} {0, 1} (by decide))
  have a2 := agr_mul (ag H 0 2 {1, 3, 4} {1, 2, 3} (by decide)) (ag H 1 2 {0, 1, 3} {2, 3, 4} (by decide))
  rw [BS_inter_eq H 2 _ _ {0} p04 (by decide)] at a1
  rw [BS_inter_eq H 2 _ _ {2, 3} p123 (by decide)] at a2
  have := agr_add a1 a2
  rw [BS_union 2 _ _ {0, 2, 3} (by decide) (by decide), AS_compl' H 1 {2, 4} {0, 1, 3} (by decide),
    AS_compl' H 0 {0, 2} {1, 3, 4} (by decide)] at this
  exact this

theorem C1_right (H : Setup S Ω sA sB) : C1m S sA * sA = C1m S sA := by
  unfold C1m; simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, sA_idem H, AS_right H]
theorem C2_right (H : Setup S Ω sA sB) : C2m S sA * sA = C2m S sA := by
  unfold C2m; simp only [Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul, sA_idem H, AS_right H]

/-- One-sided zero relations from Table 5. -/
theorem tab (H : Setup S Ω sA sB) (x : Fin 4) (a : Fin 5) (y : Fin 3) (U : Finset (Fin 5))
    (C : Matrix S.Alice S.Alice ℂ) (hC : Agr Ω C (BS S sB y U)) (hCs : C * sA = C)
    (hl : ∀ b ∈ U, rawZ x y a b = 0) : Ac S sA x a * C = 0 := by
  have h0 : (aliceOp (Ac S sA x a * C) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
    rw [aliceOp_mul, ← mulVec_mulVec, hC, mulVec_mulVec, aliceOp_bobOp]
    rw [show (jointOp (Ac S sA x a) (BS S sB y U) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) =
      jointOp (AS S sA x {a}) (BS S sB y U) by rw [AS_single], jointOp_sums H]
    rw [Finset.sum_singleton]
    apply Finset.sum_eq_zero; intro b hb
    exact zero_of_lose H x y a b (lose (hl b hb))
  have := faithA H _ h0
  rwa [Matrix.mul_assoc, hCs] at this

theorem agr_sC (H : Setup S Ω sA sB) {C : Matrix S.Alice S.Alice ℂ} {y : Fin 3} {U V : Finset (Fin 5)}
    (hC : Agr Ω C (BS S sB y U)) (hV : Uᶜ = V) : Agr Ω (sA - C) (BS S sB y V) := by
  rw [BS_compl' H y U V hV]; exact agr_sub (agr_s H) hC

end Crux

section Crux2

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem L_zero' (x : Fin 4) : L S sA x 0 = 0 := by simp [L]
theorem L_one' (H : Setup S Ω sA sB) (x : Fin 4) : L S sA x (fun _ => 1) = sA := (L_sA H x).symm

theorem ind_eq (T : Finset (Fin 5)) : (fun a : Fin 5 => if a ∈ T then (1 : ℂ) else 0) =
    fun a => if a ∈ T then 1 else 0 := rfl

theorem hHh (H : Setup S Ω sA sB) : L S sA 0 vH = sA - PP S sA 4 := by
  rw [show vH = (fun _ => 1) - Pi.single 4 1 from by funext a; fin_cases a <;> simp [vH],
    ← L_sub, L_one' H, ← PP4_L0]

theorem hHh1 (H : Setup S Ω sA sB) : L S sA 1 wH = L S sA 0 vH := by rw [Hh_eq1 H, Hh_eq H]

theorem hr_rep (H : Setup S Ω sA sB) : L S sA 0 vr =
    AS S sA 0 {1, 2} + AS S sA 0 {1, 2} - sA + PP S sA 4 := by
  rw [show vr = (fun a => if a ∈ ({1, 2} : Finset (Fin 5)) then 1 else 0) +
      (fun a => if a ∈ ({1, 2} : Finset (Fin 5)) then 1 else 0) - (fun _ => 1) + Pi.single 4 1 from by
      funext a; fin_cases a <;> simp [vr] <;> norm_num,
    ← L_add, ← L_sub, ← L_add, ← AS_L, L_one' H, ← PP4_L0]

theorem hs_rep (H : Setup S Ω sA sB) : L S sA 1 ws =
    AS S sA 1 {0, 2, 3} + AS S sA 1 {0, 2, 3} - sA - PP S sA 4 := by
  rw [show ws = (fun a => if a ∈ ({0, 2, 3} : Finset (Fin 5)) then 1 else 0) +
      (fun a => if a ∈ ({0, 2, 3} : Finset (Fin 5)) then 1 else 0) - (fun _ => 1) - Pi.single 0 1 from by
      funext a; fin_cases a <;> simp [ws] <;> norm_num,
    ← L_sub, ← L_sub, ← L_add, ← AS_L, L_one' H, ← PP4_L1 H]

theorem hrp_rep (H : Setup S Ω sA sB) : L S sA 0 vrp =
    sA - PP S sA 4 - AS S sA 0 {0, 2} - AS S sA 0 {0, 2} := by
  rw [show vrp = (fun _ => 1) - Pi.single 4 1 - (fun a => if a ∈ ({0, 2} : Finset (Fin 5)) then 1 else 0) -
      (fun a => if a ∈ ({0, 2} : Finset (Fin 5)) then 1 else 0) from by
      funext a; fin_cases a <;> simp [vrp] <;> norm_num,
    ← L_sub, ← L_sub, ← L_sub, ← AS_L, L_one' H, ← PP4_L0]

theorem hsp_rep (H : Setup S Ω sA sB) : L S sA 1 wsp =
    AS S sA 1 {2, 4} + AS S sA 1 {2, 4} - sA + PP S sA 4 := by
  rw [show wsp = (fun a => if a ∈ ({2, 4} : Finset (Fin 5)) then 1 else 0) +
      (fun a => if a ∈ ({2, 4} : Finset (Fin 5)) then 1 else 0) - (fun _ => 1) + Pi.single 0 1 from by
      funext a; fin_cases a <;> simp [wsp] <;> norm_num,
    ← L_add, ← L_sub, ← L_add, ← AS_L, L_one' H, ← PP4_L1 H]

/-- Products of coarse sums with `P₄`. -/
theorem prodL0 (H : Setup S Ω sA sB) (T : Finset (Fin 5)) (h4 : 4 ∉ T) :
    AS S sA 0 T * PP S sA 4 = 0 ∧ PP S sA 4 * AS S sA 0 T = 0 := by
  constructor
  · rw [AS_L, PP4_L0, L0m H _ _ 0 (by intro a; by_cases ha : a = 4 <;> simp [ha, h4, Pi.single_apply]), L_zero']
  · rw [AS_L, PP4_L0, L0m H _ _ 0 (by intro a; by_cases ha : a = 4 <;> simp [ha, h4, Pi.single_apply]), L_zero']

theorem prodL1 (H : Setup S Ω sA sB) (T : Finset (Fin 5)) (h0 : 0 ∈ T) :
    AS S sA 1 T * PP S sA 4 = PP S sA 4 ∧ PP S sA 4 * AS S sA 1 T = PP S sA 4 := by
  constructor
  · rw [AS_L, PP4_L1 H, L1m H _ _ (Pi.single 0 1) (by intro a; by_cases ha : a = 0 <;> simp [ha, h0, Pi.single_apply])]
  · rw [AS_L, PP4_L1 H, L1m H _ _ (Pi.single 0 1) (by intro a; by_cases ha : a = 0 <;> simp [ha, h0, Pi.single_apply])]

theorem prodL1' (H : Setup S Ω sA sB) (T : Finset (Fin 5)) (h0 : 0 ∉ T) :
    AS S sA 1 T * PP S sA 4 = 0 ∧ PP S sA 4 * AS S sA 1 T = 0 := by
  constructor
  · rw [AS_L, PP4_L1 H, L1m H _ _ 0 (by intro a; by_cases ha : a = 0 <;> simp [ha, h0, Pi.single_apply]), L_zero']
  · rw [AS_L, PP4_L1 H, L1m H _ _ 0 (by intro a; by_cases ha : a = 0 <;> simp [ha, h0, Pi.single_apply]), L_zero']

theorem PP44 (H : Setup S Ω sA sB) : PP S sA 4 * PP S sA 4 = PP S sA 4 := by
  have := PP_mul H 4 4; simpa using this

theorem rs_comm (H : Setup S Ω sA sB) : L S sA 0 vr * L S sA 1 ws = L S sA 1 ws * L S sA 0 vr := by
  rw [hr_rep H, hs_rep H]
  exact comm1 _ _ _ _ (FG1 H) (AS_left H 0 _) (AS_right H 0 _) (AS_left H 1 _) (AS_right H 1 _)
    (PP_left H 4) (PP_right H 4) (prodL0 H {1, 2} (by decide)).1 (prodL0 H {1, 2} (by decide)).2
    (prodL1 H {0, 2, 3} (by decide)).1 (prodL1 H {0, 2, 3} (by decide)).2 (sA_idem H) (PP44 H)

theorem rpsp_comm (H : Setup S Ω sA sB) : L S sA 0 vrp * L S sA 1 wsp = L S sA 1 wsp * L S sA 0 vrp := by
  rw [hrp_rep H, hsp_rep H]
  exact comm2 _ _ _ _ (FG2 H) (AS_left H 0 _) (AS_right H 0 _) (AS_left H 1 _) (AS_right H 1 _)
    (PP_left H 4) (PP_right H 4) (prodL0 H {0, 2} (by decide)).1 (prodL0 H {0, 2} (by decide)).2
    (prodL1' H {2, 4} (by decide)).1 (prodL1' H {2, 4} (by decide)).2 (sA_idem H) (PP44 H)

theorem HC1 (H : Setup S Ω sA sB) : L S sA 0 vH * C1m S sA + L S sA 0 vH * C1m S sA =
    L S sA 0 vH - L S sA 0 vr * L S sA 1 ws := by
  rw [hHh H, hr_rep H, hs_rep H]
  exact c1rel _ _ _ _ (AS_left H 0 _) (AS_right H 0 _) (AS_left H 1 _) (AS_right H 1 _)
    (PP_left H 4) (PP_right H 4) (prodL0 H {1, 2} (by decide)).1 (prodL0 H {1, 2} (by decide)).2
    (prodL1 H {0, 2, 3} (by decide)).1 (prodL1 H {0, 2, 3} (by decide)).2 (sA_idem H) (PP44 H)

theorem HC2 (H : Setup S Ω sA sB) : L S sA 0 vH * C2m S sA + L S sA 0 vH * C2m S sA =
    L S sA 0 vH - L S sA 0 vrp * L S sA 1 wsp := by
  rw [hHh H, hrp_rep H, hsp_rep H]
  exact c2rel _ _ _ _ (AS_left H 0 _) (AS_right H 0 _) (AS_left H 1 _) (AS_right H 1 _)
    (PP_left H 4) (PP_right H 4) (prodL0 H {0, 2} (by decide)).1 (prodL0 H {0, 2} (by decide)).2
    (prodL1' H {2, 4} (by decide)).1 (prodL1' H {2, 4} (by decide)).2 (sA_idem H) (PP44 H)

end Crux2

section Crux3

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem sC_right (H : Setup S Ω sA sB) (C : Matrix S.Alice S.Alice ℂ) (hC : C * sA = C) :
    (sA - C) * sA = sA - C := by rw [Matrix.sub_mul, sA_idem H, hC]

theorem K4' (H : Setup S Ω sA sB) : (PP S sA 1 + PP S sA 2) * (C1m S sA - C2m S sA) = 0 := by
  have t1 := tab H 2 0 1 {0, 4} _ (agr_sC H (agrC1 H) (by decide)) (sC_right H _ (C1_right H)) (by decide)
  have t2 := tab H 2 1 1 {1, 2, 3} _ (agrC1 H) (C1_right H) (by decide)
  have t3 := tab H 2 0 2 {1, 4} _ (agr_sC H (agrC2 H) (by decide)) (sC_right H _ (C2_right H)) (by decide)
  have t4 := tab H 2 1 2 {0, 2, 3} _ (agrC2 H) (C2_right H) (by decide)
  rw [Matrix.mul_sub, Ac_right H, sub_eq_zero] at t1 t3
  rw [← e2a H, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, ← t1, ← t3, t2, t4, sub_self]

theorem K5' (H : Setup S Ω sA sB) : (PP S sA 0 + PP S sA 3) * (sA - C1m S sA - C2m S sA) = 0 := by
  have t5 := tab H 3 0 1 {1, 2, 3} _ (agrC1 H) (C1_right H) (by decide)
  have t6 := tab H 3 1 1 {0, 4} _ (agr_sC H (agrC1 H) (by decide)) (sC_right H _ (C1_right H)) (by decide)
  have t7 := tab H 3 0 2 {1, 4} _ (agr_sC H (agrC2 H) (by decide)) (sC_right H _ (C2_right H)) (by decide)
  have t8 := tab H 3 1 2 {0, 2, 3} _ (agrC2 H) (C2_right H) (by decide)
  rw [Matrix.mul_sub, Ac_right H, sub_eq_zero] at t6 t7
  rw [← e3a H]
  simp only [Matrix.mul_sub, Matrix.add_mul, Ac_right H, t5, t8]
  rw [← t6, ← t7]; abel

theorem PPsum_mul (H : Setup S Ω sA sB) (i j : Fin 5) (hij : i ≠ j) (hi : i ≠ 4) (hj : j ≠ 4) :
    (PP S sA i + PP S sA j) * (PP S sA 0 + PP S sA 1 + PP S sA 2 + PP S sA 3) = PP S sA i + PP S sA j := by
  simp only [Matrix.add_mul, Matrix.mul_add, PP_mul H]
  fin_cases i <;> fin_cases j <;> simp_all <;> abel

theorem Z12 (H : Setup S Ω sA sB) : L S sA 0 vZ1 * L S sA 1 wZ2 = (PP S sA 0 + PP S sA 3) - (PP S sA 1 + PP S sA 2) ∧
    L S sA 1 wZ2 * L S sA 0 vZ1 = (PP S sA 0 + PP S sA 3) - (PP S sA 1 + PP S sA 2) := by
  rw [Z1_eq H, Z2_eq H]
  constructor <;>
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, PP_mul H]
    simp
    abel

theorem anti (H : Setup S Ω sA sB) :
    L S sA 0 vr * L S sA 1 wZ2 = -(L S sA 1 wZ2 * L S sA 0 vr) ∧
    L S sA 1 ws * L S sA 0 vZ1 = -(L S sA 0 vZ1 * L S sA 1 ws) := by
  set Hh := L S sA 0 vH with hHdef
  set r := L S sA 0 vr
  set s := L S sA 1 ws
  set rp := L S sA 0 vrp
  set sp := L S sA 1 wsp
  set Z1 := L S sA 0 vZ1
  set Z2 := L S sA 1 wZ2
  have hH1 : L S sA 1 wH = Hh := hHh1 H
  have c0 : ∀ (c d e : Fin 5 → ℂ), (∀ a, c a * d a = e a) → L S sA 0 c * L S sA 0 d = L S sA 0 e :=
    fun c d e h => L0m H c d e h
  have c1 : ∀ (c d e : Fin 5 → ℂ), (∀ a, c a * d a = e a) → L S sA 1 c * L S sA 1 d = L S sA 1 e :=
    fun c d e h => L1m H c d e h
  have hHr : Hh * r = r := c0 _ _ _ (by intro a; fin_cases a <;> simp [vH, vr])
  have hrH : r * Hh = r := c0 _ _ _ (by intro a; fin_cases a <;> simp [vH, vr])
  have hHs : Hh * s = s := by rw [← hH1]; exact c1 _ _ _ (by intro a; fin_cases a <;> simp [wH, ws])
  have hsH : s * Hh = s := by rw [← hH1]; exact c1 _ _ _ (by intro a; fin_cases a <;> simp [wH, ws])
  have hZ1H : Z1 * Hh = Z1 := c0 _ _ _ (by intro a; fin_cases a <;> simp [vH, vZ1])
  have hHZ1 : Hh * Z1 = Z1 := c0 _ _ _ (by intro a; fin_cases a <;> simp [vH, vZ1])
  have hZ2H : Z2 * Hh = Z2 := by rw [← hH1]; exact c1 _ _ _ (by intro a; fin_cases a <;> simp [wH, wZ2])
  have hHZ2 : Hh * Z2 = Z2 := by rw [← hH1]; exact c1 _ _ _ (by intro a; fin_cases a <;> simp [wH, wZ2])
  have hr2 : r * r = Hh := c0 _ _ _ (by intro a; fin_cases a <;> simp [vH, vr])
  have hs2 : s * s = Hh := by rw [← hH1]; exact c1 _ _ _ (by intro a; fin_cases a <;> simp [wH, ws])
  have hZ12 : Z1 * Z1 = Hh := c0 _ _ _ (by intro a; fin_cases a <;> simp [vH, vZ1])
  have hZ22 : Z2 * Z2 = Hh := by rw [← hH1]; exact c1 _ _ _ (by intro a; fin_cases a <;> simp [wH, wZ2])
  have hZc : Z1 * Z2 = Z2 * Z1 := by rw [(Z12 H).1, (Z12 H).2]
  have hrp : rp = Z1 * r := (c0 _ _ _ (by intro a; fin_cases a <;> simp [vZ1, vr, vrp])).symm
  have hsp : sp = Z2 * s := (c1 _ _ _ (by intro a; fin_cases a <;> simp [wZ2, ws, wsp])).symm
  -- (C.6) ⇒ `rs = -Z₁Z₂ r's'`
  have hP12H : (PP S sA 1 + PP S sA 2) * Hh = PP S sA 1 + PP S sA 2 := by
    rw [hHdef, Hh_eq H]; exact PPsum_mul H 1 2 (by decide) (by decide) (by decide)
  have hP03H : (PP S sA 0 + PP S sA 3) * Hh = PP S sA 0 + PP S sA 3 := by
    rw [hHdef, Hh_eq H]; exact PPsum_mul H 0 3 (by decide) (by decide) (by decide)
  have k4 := K4' H
  have k5 := K5' H
  have hc1 := HC1 H
  have hc2 := HC2 H
  have h4 : (PP S sA 1 + PP S sA 2) * (r * s - rp * sp) = 0 := by
    have eX : r * s - rp * sp = (Hh * C2m S sA + Hh * C2m S sA) - (Hh * C1m S sA + Hh * C1m S sA) := by
      rw [hc1, hc2]; abel
    rw [eX]
    simp only [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, hP12H]
    rw [Matrix.mul_sub, sub_eq_zero] at k4
    rw [k4, sub_self]
  have h5 : (PP S sA 0 + PP S sA 3) * (r * s + rp * sp) = 0 := by
    have eX : r * s + rp * sp = (Hh - (Hh * C1m S sA + Hh * C1m S sA)) + (Hh - (Hh * C2m S sA + Hh * C2m S sA)) := by
      rw [hc1, hc2]; abel
    rw [eX]
    simp only [Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc, hP03H]
    simp only [Matrix.mul_sub] at k5
    rw [show (PP S sA 0 + PP S sA 3) * sA = PP S sA 0 + PP S sA 3 by
      rw [Matrix.add_mul, PP_right H, PP_right H]] at k5
    have e : PP S sA 0 + PP S sA 3 - ((PP S sA 0 + PP S sA 3) * C1m S sA + (PP S sA 0 + PP S sA 3) * C1m S sA) +
        (PP S sA 0 + PP S sA 3 - ((PP S sA 0 + PP S sA 3) * C2m S sA + (PP S sA 0 + PP S sA 3) * C2m S sA)) =
        (PP S sA 0 + PP S sA 3 - (PP S sA 0 + PP S sA 3) * C1m S sA - (PP S sA 0 + PP S sA 3) * C2m S sA) +
        (PP S sA 0 + PP S sA 3 - (PP S sA 0 + PP S sA 3) * C1m S sA - (PP S sA 0 + PP S sA 3) * C2m S sA) := by
      abel
    rw [e, k5, add_zero]
  have hsum : (PP S sA 1 + PP S sA 2) + (PP S sA 0 + PP S sA 3) = Hh := by rw [hHdef, Hh_eq H]; abel
  have hstar := star_of Hh (r * s) (rp * sp) (Z1 * Z2) _ _ hsum (Z12 H).1.symm
    (by rw [← Matrix.mul_assoc, hHr]) h4 h5
  exact crux Hh r s rp sp Z1 Z2 hHr hrH hHs hsH hZ1H hHZ1 hZ2H hHZ2 hr2 hs2 hZ12 hZ22 hZc
    (rs_comm H) (rpsp_comm H) hrp hsp hstar

end Crux3

/-! ## Exchange relations -/

theorem half_cancel {n : Type} (A B : Matrix n n ℂ) (h : A + A = B + B) : A = B := by
  have : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero this

section Exch

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem pp2 (H : Setup S Ω sA sB) (i j k l m : Fin 5)
    (h : (PP S sA i + PP S sA j) * (PP S sA k + PP S sA l) =
      (if i = k then PP S sA i else 0) + (if i = l then PP S sA i else 0) +
      ((if j = k then PP S sA j else 0) + (if j = l then PP S sA j else 0)))
    (hm : (if i = k then PP S sA i else 0) + (if i = l then PP S sA i else 0) +
      ((if j = k then PP S sA j else 0) + (if j = l then PP S sA j else 0)) = PP S sA m) :
    (PP S sA i + PP S sA j) * (PP S sA k + PP S sA l) = PP S sA m := by rw [h, hm]

theorem pp2e (H : Setup S Ω sA sB) (i j k l : Fin 5) :
    (PP S sA i + PP S sA j) * (PP S sA k + PP S sA l) =
      (if i = k then PP S sA i else 0) + (if i = l then PP S sA i else 0) +
      ((if j = k then PP S sA j else 0) + (if j = l then PP S sA j else 0)) := by
  simp only [Matrix.add_mul, Matrix.mul_add, PP_mul H]; abel

theorem rp_eq0 (H : Setup S Ω sA sB) : L S sA 0 vrp = L S sA 0 vZ1 * L S sA 0 vr :=
  (L0m H _ _ _ (by intro a; fin_cases a <;> simp [vZ1, vr, vrp])).symm
theorem sp_eq1 (H : Setup S Ω sA sB) : L S sA 1 wsp = L S sA 1 wZ2 * L S sA 1 ws :=
  (L1m H _ _ _ (by intro a; fin_cases a <;> simp [wZ2, ws, wsp])).symm

theorem swap_half {n : Type} [Fintype n] [DecidableEq n] (t A B : Matrix n n ℂ)
    (hsum : t * (A + B) = (A + B) * t) (hanti : t * (A - B) = -((A - B) * t)) :
    t * A = B * t ∧ t * B = A * t := by
  constructor
  · apply half_cancel
    have e1 : t * A + t * A = t * (A + B) + t * (A - B) := by
      simp only [Matrix.mul_add, Matrix.mul_sub]; abel
    have e2 : (A + B) * t + -((A - B) * t) = B * t + B * t := by
      simp only [Matrix.add_mul, Matrix.sub_mul]; abel
    rw [e1, hsum, hanti, e2]
  · apply half_cancel
    have e1 : t * B + t * B = t * (A + B) - t * (A - B) := by
      simp only [Matrix.mul_add, Matrix.mul_sub]; abel
    have e2 : (A + B) * t - -((A - B) * t) = A * t + A * t := by
      simp only [Matrix.add_mul, Matrix.sub_mul]; abel
    rw [e1, hsum, hanti, e2]

theorem exch (H : Setup S Ω sA sB) :
    L S sA 0 vrp * PP S sA 0 = PP S sA 1 * L S sA 0 vrp ∧
    L S sA 0 vrp * PP S sA 1 = PP S sA 0 * L S sA 0 vrp ∧
    L S sA 0 vrp * PP S sA 2 = PP S sA 3 * L S sA 0 vrp ∧
    L S sA 0 vrp * PP S sA 3 = PP S sA 2 * L S sA 0 vrp ∧
    L S sA 1 wsp * PP S sA 0 = PP S sA 2 * L S sA 1 wsp ∧
    L S sA 1 wsp * PP S sA 2 = PP S sA 0 * L S sA 1 wsp ∧
    L S sA 1 wsp * PP S sA 1 = PP S sA 3 * L S sA 1 wsp ∧
    L S sA 1 wsp * PP S sA 3 = PP S sA 1 * L S sA 1 wsp := by
  obtain ⟨ha, hb⟩ := anti H
  have hZc : L S sA 0 vZ1 * L S sA 1 wZ2 = L S sA 1 wZ2 * L S sA 0 vZ1 := by rw [(Z12 H).1, (Z12 H).2]
  have hrpZ2 : L S sA 0 vrp * L S sA 1 wZ2 = -(L S sA 1 wZ2 * L S sA 0 vrp) := by
    rw [rp_eq0 H, Matrix.mul_assoc, ha, Matrix.mul_neg, ← Matrix.mul_assoc, hZc, Matrix.mul_assoc]
  have hspZ1 : L S sA 1 wsp * L S sA 0 vZ1 = -(L S sA 0 vZ1 * L S sA 1 wsp) := by
    rw [sp_eq1 H, Matrix.mul_assoc, hb, Matrix.mul_neg, ← Matrix.mul_assoc, ← hZc, Matrix.mul_assoc]
  have c01 : L S sA 0 vrp * (PP S sA 0 + PP S sA 1) = (PP S sA 0 + PP S sA 1) * L S sA 0 vrp := by
    rw [← e0a H, L_single 0 0, L_single 0 1, L_add, L0m H _ _ _ (fun a => rfl), L0m H _ _ _ (fun a => rfl)]
    apply L_ext; funext a; ring
  have c23 : L S sA 0 vrp * (PP S sA 2 + PP S sA 3) = (PP S sA 2 + PP S sA 3) * L S sA 0 vrp := by
    rw [← e0b H, L_single 0 2, L_single 0 3, L_add, L0m H _ _ _ (fun a => rfl), L0m H _ _ _ (fun a => rfl)]
    apply L_ext; funext a; ring
  have d02 : L S sA 1 wsp * (PP S sA 0 + PP S sA 2) = (PP S sA 0 + PP S sA 2) * L S sA 1 wsp := by
    rw [← e1a H, L_single 1 1, L_single 1 2, L_add, L1m H _ _ _ (fun a => rfl), L1m H _ _ _ (fun a => rfl)]
    apply L_ext; funext a; ring
  have d13 : L S sA 1 wsp * (PP S sA 1 + PP S sA 3) = (PP S sA 1 + PP S sA 3) * L S sA 1 wsp := by
    rw [← e1b H, L_single 1 3, L_single 1 4, L_add, L1m H _ _ _ (fun a => rfl), L1m H _ _ _ (fun a => rfl)]
    apply L_ext; funext a; ring
  have sr := swap_half (L S sA 0 vrp) (PP S sA 0 + PP S sA 2) (PP S sA 1 + PP S sA 3) (by
      rw [show (PP S sA 0 + PP S sA 2) + (PP S sA 1 + PP S sA 3) = (PP S sA 0 + PP S sA 1) + (PP S sA 2 + PP S sA 3)
        by abel, Matrix.mul_add, Matrix.add_mul, c01, c23])
    (by rw [← Z2_eq H]; exact hrpZ2)
  have ss := swap_half (L S sA 1 wsp) (PP S sA 0 + PP S sA 1) (PP S sA 2 + PP S sA 3) (by
      rw [show (PP S sA 0 + PP S sA 1) + (PP S sA 2 + PP S sA 3) = (PP S sA 0 + PP S sA 2) + (PP S sA 1 + PP S sA 3)
        by abel, Matrix.mul_add, Matrix.add_mul, d02, d13])
    (by rw [← Z1_eq H]; exact hspZ1)
  have q : ∀ (i j k l m : Fin 5), (PP S sA i + PP S sA j) * (PP S sA k + PP S sA l) =
      (if i = k then PP S sA i else 0) + (if i = l then PP S sA i else 0) +
      ((if j = k then PP S sA j else 0) + (if j = l then PP S sA j else 0)) := fun i j k l _ => pp2e H i j k l
  have P0e : PP S sA 0 = (PP S sA 0 + PP S sA 1) * (PP S sA 0 + PP S sA 2) := by rw [pp2e H]; simp
  have P1e : PP S sA 1 = (PP S sA 0 + PP S sA 1) * (PP S sA 1 + PP S sA 3) := by rw [pp2e H]; simp
  have P2e : PP S sA 2 = (PP S sA 2 + PP S sA 3) * (PP S sA 0 + PP S sA 2) := by rw [pp2e H]; simp
  have P3e : PP S sA 3 = (PP S sA 2 + PP S sA 3) * (PP S sA 1 + PP S sA 3) := by rw [pp2e H]; simp
  have P0f : PP S sA 0 = (PP S sA 0 + PP S sA 2) * (PP S sA 0 + PP S sA 1) := by rw [pp2e H]; simp
  have P1f : PP S sA 1 = (PP S sA 1 + PP S sA 3) * (PP S sA 0 + PP S sA 1) := by rw [pp2e H]; simp
  have P2f : PP S sA 2 = (PP S sA 0 + PP S sA 2) * (PP S sA 2 + PP S sA 3) := by rw [pp2e H]; simp
  have P3f : PP S sA 3 = (PP S sA 1 + PP S sA 3) * (PP S sA 2 + PP S sA 3) := by rw [pp2e H]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [P0e]
    rw [← Matrix.mul_assoc, c01, Matrix.mul_assoc, sr.1, ← Matrix.mul_assoc, ← P1e]
  · conv_lhs => rw [P1e]
    rw [← Matrix.mul_assoc, c01, Matrix.mul_assoc, sr.2, ← Matrix.mul_assoc, ← P0e]
  · conv_lhs => rw [P2e]
    rw [← Matrix.mul_assoc, c23, Matrix.mul_assoc, sr.1, ← Matrix.mul_assoc, ← P3e]
  · conv_lhs => rw [P3e]
    rw [← Matrix.mul_assoc, c23, Matrix.mul_assoc, sr.2, ← Matrix.mul_assoc, ← P2e]
  · conv_lhs => rw [P0f]
    rw [← Matrix.mul_assoc, d02, Matrix.mul_assoc, ss.1, ← Matrix.mul_assoc, ← P2f]
  · conv_lhs => rw [P2f]
    rw [← Matrix.mul_assoc, d02, Matrix.mul_assoc, ss.2, ← Matrix.mul_assoc, ← P0f]
  · conv_lhs => rw [P1f]
    rw [← Matrix.mul_assoc, d13, Matrix.mul_assoc, ss.1, ← Matrix.mul_assoc, ← P3f]
  · conv_lhs => rw [P3f]
    rw [← Matrix.mul_assoc, d13, Matrix.mul_assoc, ss.2, ← Matrix.mul_assoc, ← P1f]

end Exch

/-! ## Orthonormal bases of ranges of projections -/

theorem exists_basis {n : Type} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) (hH : Pᴴ = P)
    (hP : P * P = P) : ∃ (k : ℕ) (V : Matrix n (Fin k) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  have hρ : P.IsHermitian := hH
  set U : Matrix n n ℂ := (hρ.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  set d : n → ℂ := RCLike.ofReal ∘ hρ.eigenvalues with hd
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : P = U * diagonal d * star U := by
    have := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hdd : ∀ i, d i * d i = d i := by
    have e : diagonal d * diagonal d = diagonal d := by
      have h1 : star U * P * U = diagonal d := by
        rw [hspec]
        calc star U * (U * diagonal d * star U) * U = (star U * U) * diagonal d * (star U * U) := by
              simp only [Matrix.mul_assoc]
          _ = diagonal d := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [← h1]
      calc star U * P * U * (star U * P * U) = star U * P * (U * star U) * P * U := by
            simp only [Matrix.mul_assoc]
        _ = star U * P * U := by
            rw [hU2, Matrix.mul_one, Matrix.mul_assoc (star U) P P, hP]
    intro i
    have := congrFun (congrFun e i) i
    simpa [diagonal_mul_diagonal] using this
  set T : Finset n := Finset.univ.filter (fun i => d i ≠ 0) with hT
  set e : Fin T.card ≃ T := T.equivFin.symm
  refine ⟨T.card, Matrix.of fun α j => U α (e j), ?_, ?_⟩
  · ext j j'
    have := congrFun (congrFun hU1 (e j)) (e j')
    simp only [mul_apply, conjTranspose_apply, one_apply, star_eq_conjTranspose, of_apply] at this ⊢
    rw [this]
    simp [Subtype.ext_iff, e.injective.eq_iff]
  · ext α β
    rw [hspec]
    simp only [mul_apply, conjTranspose_apply, diagonal, of_apply, star_eq_conjTranspose]
    have h1 : ∀ i, U α i * d i * star (U β i) = if i ∈ T then U α i * star (U β i) else 0 := by
      intro i
      have hdi := hdd i
      by_cases h0 : d i = 0
      · have : i ∉ T := by simp [hT, h0]
        simp [this, h0]
      · have h1' : d i = 1 := by
          have := mul_left_cancel₀ h0 (hdi.trans (mul_one (d i)).symm); exact this
        have : i ∈ T := by simp [hT, h0]
        simp [this, h1']
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.sum_filter]
    rw [show (Finset.univ.filter fun i => i ∈ T) = T by ext; simp]
    rw [← Finset.sum_coe_sort T, ← e.sum_comp]

/-! ## Generic frames -/

/-- The Klein-four product table on `Fin 4`. -/
def xr (i j : Fin 4) : Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] i j

theorem xr_self (i : Fin 4) : xr i i = 0 := by fin_cases i <;> rfl
theorem xr_zero (i : Fin 4) : xr i 0 = i := by fin_cases i <;> rfl
theorem zero_xr (i : Fin 4) : xr 0 i = i := by fin_cases i <;> rfl
theorem xr_eq_zero (i j : Fin 4) : xr i j = 0 ↔ i = j := by fin_cases i <;> fin_cases j <;> decide
theorem xr_assoc (i j k : Fin 4) : xr (xr i j) k = xr i (xr j k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
theorem xr_comm (i j : Fin 4) : xr i j = xr j i := by fin_cases i <;> fin_cases j <;> rfl

structure Frame {n : Type} [Fintype n] [DecidableEq n] (P : Fin 4 → Matrix n n ℂ) (P4 : Matrix n n ℂ)
    (τ : Fin 4 → Matrix n n ℂ) (s : Matrix n n ℂ) : Prop where
  hPP : ∀ i j, P i * P j = if i = j then P i else 0
  hPP4 : ∀ i, P i * P4 = 0
  hP4P : ∀ i, P4 * P i = 0
  hP44 : P4 * P4 = P4
  hsum : ∑ i, P i + P4 = s
  hPH : ∀ i, (P i)ᴴ = P i
  hP4H : P4ᴴ = P4
  hτH : ∀ i, (τ i)ᴴ = τ i
  hτ0 : τ 0 = ∑ i, P i
  hττ : ∀ i j, τ i * τ j = τ (xr i j)
  hτP : ∀ i j, τ i * P j = P (xr j i) * τ i
  hτP4 : ∀ i, τ i * P4 = 0

section FrameLemmas

variable {n : Type} [Fintype n] [DecidableEq n] {P : Fin 4 → Matrix n n ℂ} {P4 : Matrix n n ℂ}
  {τ : Fin 4 → Matrix n n ℂ} {s : Matrix n n ℂ}

theorem Frame.P4τ (F : Frame P P4 τ s) (i : Fin 4) : P4 * τ i = 0 := by
  have := congrArg conjTranspose (F.hτP4 i)
  rwa [conjTranspose_mul, F.hτH, F.hP4H, conjTranspose_zero] at this

theorem Frame.P0τP0 (F : Frame P P4 τ s) (m : Fin 4) : P 0 * τ m * P 0 = if m = 0 then P 0 else 0 := by
  rw [Matrix.mul_assoc, F.hτP, zero_xr, ← Matrix.mul_assoc, F.hPP]
  by_cases hm : m = 0
  · subst hm; simp only [if_true, F.hτ0, Matrix.mul_sum, F.hPP]; simp
  · simp [Ne.symm hm, hm]

variable {k l : ℕ} (V0 : Matrix n (Fin k) ℂ) (V4 : Matrix n (Fin l) ℂ)

/-- The frame rows `W_i = V₀† τ_i`. -/
def Wr (i : Fin 4) : Matrix (Fin k) n ℂ := V0ᴴ * τ i

theorem V0_P0 (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1) : P 0 * V0 = V0 := by
  rw [← hV0, Matrix.mul_assoc, hV0', Matrix.mul_one]
theorem V0H_P0 (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1) : V0ᴴ * P 0 = V0ᴴ := by
  rw [← hV0, ← Matrix.mul_assoc, hV0', Matrix.one_mul]

theorem W_tau_W (F : Frame P P4 τ s) (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1) (m : Fin 4) :
    V0ᴴ * τ m * V0 = if m = 0 then 1 else 0 := by
  have := F.P0τP0 m
  calc V0ᴴ * τ m * V0 = (V0ᴴ * P 0) * τ m * (P 0 * V0) := by
        rw [V0H_P0 V0 hV0 hV0', V0_P0 V0 hV0 hV0']
    _ = V0ᴴ * (P 0 * τ m * P 0) * V0 := by simp only [Matrix.mul_assoc]
    _ = if m = 0 then 1 else 0 := by
        rw [this]; split_ifs
        · rw [V0H_P0 V0 hV0 hV0', hV0']
        · simp

end FrameLemmas

section FrameMat

variable {n : Type} [Fintype n] [DecidableEq n] {P : Fin 4 → Matrix n n ℂ} {P4 : Matrix n n ℂ}
  {τ : Fin 4 → Matrix n n ℂ} {s : Matrix n n ℂ} {k l : ℕ}

/-- The rows `(i, κ) ↦ (V₀† τ_i)_κ`. -/
def R1 (V0 : Matrix n (Fin k) ℂ) (τ : Fin 4 → Matrix n n ℂ) : Matrix (Fin 4 × Fin k) n ℂ :=
  Matrix.of fun p α => (V0ᴴ * τ p.1) p.2 α

/-- The frame identification. -/
def Cf (V0 : Matrix n (Fin k) ℂ) (V4 : Matrix n (Fin l) ℂ) (τ : Fin 4 → Matrix n n ℂ) :
    Matrix ((Fin 4 × Fin k) ⊕ Fin l) n ℂ := Matrix.fromRows (R1 V0 τ) V4ᴴ

theorem Cf_conj (V0 : Matrix n (Fin k) ℂ) (V4 : Matrix n (Fin l) ℂ) (X : Matrix n n ℂ) :
    Cf V0 V4 τ * X * (Cf V0 V4 τ)ᴴ = Matrix.fromBlocks (R1 V0 τ * X * (R1 V0 τ)ᴴ) (R1 V0 τ * X * V4)
      (V4ᴴ * X * (R1 V0 τ)ᴴ) (V4ᴴ * X * V4) := by
  unfold Cf
  rw [fromRows_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
    conjTranspose_conjTranspose]

theorem R1_entry (V0 : Matrix n (Fin k) ℂ) (F : Frame P P4 τ s) (X : Matrix n n ℂ) (i j : Fin 4) (κ κ' : Fin k) :
    (R1 V0 τ * X * (R1 V0 τ)ᴴ) (i, κ) (j, κ') = (V0ᴴ * τ i * X * τ j * V0) κ κ' := by
  have e : V0ᴴ * τ i * X * τ j * V0 = (V0ᴴ * τ i) * X * (V0ᴴ * τ j)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, F.hτH]; simp only [Matrix.mul_assoc]
  rw [e]
  simp only [mul_apply, R1, of_apply, conjTranspose_apply]

theorem R1_V4 (V0 : Matrix n (Fin k) ℂ) (V4 : Matrix n (Fin l) ℂ) (X : Matrix n n ℂ) (i : Fin 4) (κ : Fin k)
    (l' : Fin l) : (R1 V0 τ * X * V4) (i, κ) l' = (V0ᴴ * τ i * X * V4) κ l' := by
  simp only [mul_apply, R1, of_apply]

theorem R1H_R1 (V0 : Matrix n (Fin k) ℂ) : (R1 V0 τ)ᴴ * R1 V0 τ = ∑ i, (V0ᴴ * τ i)ᴴ * (V0ᴴ * τ i) := by
  ext α β
  simp only [mul_apply, conjTranspose_apply, R1, of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

variable (V0 : Matrix n (Fin k) ℂ) (V4 : Matrix n (Fin l) ℂ)

theorem V4_P4 (hV4 : V4 * V4ᴴ = P4) (hV4' : V4ᴴ * V4 = 1) : P4 * V4 = V4 := by
  rw [← hV4, Matrix.mul_assoc, hV4', Matrix.mul_one]

theorem V0H_Pm (F : Frame P P4 τ s) (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1) (m : Fin 4) :
    V0ᴴ * P m = if m = 0 then V0ᴴ else 0 := by
  calc V0ᴴ * P m = V0ᴴ * P 0 * P m := by rw [V0H_P0 V0 hV0 hV0']
    _ = V0ᴴ * (P 0 * P m) := Matrix.mul_assoc _ _ _
    _ = _ := by
        rw [F.hPP]
        by_cases h : m = 0
        · subst h; simp [V0H_P0 V0 hV0 hV0']
        · simp [h, Ne.symm h]

theorem Cf_one (F : Frame P P4 τ s) (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1)
    (hV4 : V4 * V4ᴴ = P4) (hV4' : V4ᴴ * V4 = 1) : Cf V0 V4 τ * (Cf V0 V4 τ)ᴴ = 1 := by
  have h := Cf_conj (τ := τ) V0 V4 1
  simp only [Matrix.mul_one] at h
  rw [h, ← fromBlocks_one]
  have hR4 : R1 V0 τ * V4 = 0 := by
    ext ⟨i, κ⟩ l'
    have := R1_V4 (τ := τ) V0 V4 1 i κ l'
    simp only [Matrix.mul_one] at this
    rw [this, ← V4_P4 V4 hV4 hV4', ← Matrix.mul_assoc, Matrix.mul_assoc (V0ᴴ) (τ i) P4, F.hτP4]; simp
  congr 1
  · ext ⟨i, κ⟩ ⟨j, κ'⟩
    have := R1_entry V0 F 1 i j κ κ'
    simp only [Matrix.mul_one] at this
    rw [this, Matrix.mul_assoc (V0ᴴ) (τ i) (τ j), F.hττ, W_tau_W V0 F hV0 hV0']
    by_cases hij : i = j
    · subst hij; simp [xr_self, one_apply]
    · have hx : xr i j ≠ 0 := fun h => hij ((xr_eq_zero i j).mp h)
      simp [hx, one_apply, hij]
  all_goals first
    | exact hR4
    | (rw [← conjTranspose_mul, hR4, conjTranspose_zero])
    | exact hV4'

theorem Cf_s (F : Frame P P4 τ s) (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1)
    (hV4 : V4 * V4ᴴ = P4) (hV4' : V4ᴴ * V4 = 1) : (Cf V0 V4 τ)ᴴ * Cf V0 V4 τ = s := by
  unfold Cf
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, conjTranspose_conjTranspose,
    hV4, R1H_R1, ← F.hsum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [conjTranspose_mul, conjTranspose_conjTranspose, F.hτH]
  calc τ i * V0 * (V0ᴴ * τ i) = τ i * (V0 * V0ᴴ) * τ i := by simp only [Matrix.mul_assoc]
    _ = P i := by
        rw [hV0, F.hτP, zero_xr, Matrix.mul_assoc, F.hττ, xr_self, F.hτ0, Matrix.mul_sum]
        simp only [F.hPP]; simp

end FrameMat

section FrameMat2

variable {n : Type} [Fintype n] [DecidableEq n] {P : Fin 4 → Matrix n n ℂ} {P4 : Matrix n n ℂ}
  {τ : Fin 4 → Matrix n n ℂ} {s : Matrix n n ℂ} {k l : ℕ}
  (V0 : Matrix n (Fin k) ℂ) (V4 : Matrix n (Fin l) ℂ)

theorem Cf_block (F : Frame P P4 τ s) (X : Matrix n n ℂ) (Y : Matrix (Fin 5) (Fin 5) ℂ)
    (hA : ∀ i j, V0ᴴ * τ i * X * τ j * V0 = Y i.castSucc j.castSucc • (1 : Matrix (Fin k) (Fin k) ℂ))
    (hB : ∀ i, V0ᴴ * τ i * X * V4 = 0) (hC : ∀ j, V4ᴴ * X * τ j * V0 = 0)
    (hD : V4ᴴ * X * V4 = Y 4 4 • (1 : Matrix (Fin l) (Fin l) ℂ)) :
    Cf V0 V4 τ * X * (Cf V0 V4 τ)ᴴ = blockOf Y := by
  rw [Cf_conj, blockOf]
  congr 1
  · ext ⟨i, κ⟩ ⟨j, κ'⟩
    rw [R1_entry V0 F X i j κ κ', hA i j]
    simp [kroneckerMap_apply, submatrix_apply, one_apply, Matrix.smul_apply]
  · ext ⟨i, κ⟩ l'
    rw [R1_V4, hB i]; rfl
  · ext l' ⟨j, κ'⟩
    have e : V4ᴴ * X * (R1 V0 τ)ᴴ = (R1 V0 τ * Xᴴ * V4)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hC' : ∀ j, V0ᴴ * τ j * Xᴴ * V4 = 0 := by
      intro j
      have := congrArg conjTranspose (hC j)
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, F.hτH, conjTranspose_conjTranspose,
        conjTranspose_zero] at this
      rw [← this]; simp only [Matrix.mul_assoc]
    rw [e, conjTranspose_apply, R1_V4, hC' j]; simp
  all_goals exact hD

theorem phi_P (F : Frame P P4 τ s) (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1)
    (hV4 : V4 * V4ᴴ = P4) (hV4' : V4ᴴ * V4 = 1) (j : Fin 4) :
    Cf V0 V4 τ * P j * (Cf V0 V4 τ)ᴴ = coordProj j.castSucc := by
  have hV4P : V4ᴴ * P4 = V4ᴴ := by rw [← hV4, ← Matrix.mul_assoc, hV4', Matrix.one_mul]
  have hPV4 : P j * V4 = 0 := by
    rw [← V4_P4 V4 hV4 hV4', ← Matrix.mul_assoc, F.hPP4, Matrix.zero_mul]
  have hV4Pj : V4ᴴ * P j = 0 := by rw [← hV4P, Matrix.mul_assoc, F.hP4P, Matrix.mul_zero]
  apply Cf_block V0 V4 F
  · intro i i'
    rw [Matrix.mul_assoc (V0ᴴ) (τ i) (P j), F.hτP, ← Matrix.mul_assoc, V0H_Pm V0 F hV0 hV0']
    by_cases hji : j = i
    · subst hji
      rw [xr_self, if_pos rfl, Matrix.mul_assoc (V0ᴴ) (τ j) (τ i'), F.hττ, W_tau_W V0 F hV0 hV0']
      by_cases hii : j = i'
      · subst hii; simp [Matrix.single_apply, xr_self]
      · have hx : xr j i' ≠ 0 := fun h => hii ((xr_eq_zero j i').mp h)
        simp [hx, hii, Matrix.single_apply, Fin.castSucc_inj]
    · have hx : xr j i ≠ 0 := fun h => hji ((xr_eq_zero j i).mp h)
      simp [hx, hji, Matrix.single_apply, Fin.castSucc_inj, Ne.symm hji]
  · intro i
    rw [Matrix.mul_assoc (V0ᴴ * τ i) (P j) V4, hPV4, Matrix.mul_zero]
  · intro i
    rw [hV4Pj]; simp
  · rw [hV4Pj, Matrix.zero_mul]
    have : (j.castSucc : Fin 5) ≠ 4 := by fin_cases j <;> decide
    simp [Matrix.single_apply, this]

theorem phi_P4 (F : Frame P P4 τ s) (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1)
    (hV4 : V4 * V4ᴴ = P4) (hV4' : V4ᴴ * V4 = 1) :
    Cf V0 V4 τ * P4 * (Cf V0 V4 τ)ᴴ = coordProj 4 := by
  have hV4P : V4ᴴ * P4 = V4ᴴ := by rw [← hV4, ← Matrix.mul_assoc, hV4', Matrix.one_mul]
  apply Cf_block V0 V4 F
  · intro i j
    rw [Matrix.mul_assoc (V0ᴴ) (τ i) P4, F.hτP4]; simp [Matrix.single_apply]
  · intro i; rw [Matrix.mul_assoc (V0ᴴ) (τ i) P4, F.hτP4]; simp
  · intro j; rw [Matrix.mul_assoc (V4ᴴ) P4 (τ j), F.P4τ]; simp
  · rw [hV4P, hV4']; simp [Matrix.single_apply]

/-- Image of a frame reflection: `m = 1, 2`. -/
def Rm (m : Fin 4) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun a b => if h : a.val < 4 ∧ b.val < 4 then
    (if xr ⟨a.val, h.1⟩ m = ⟨b.val, h.2⟩ then 1 else 0) else 0

theorem Rm_cs (m i j : Fin 4) : Rm m i.castSucc j.castSucc = if xr i m = j then 1 else 0 := by
  simp [Rm, Fin.castSucc]

theorem Rm_44 (m : Fin 4) : Rm m 4 4 = 0 := by simp [Rm]

theorem phi_tau (F : Frame P P4 τ s) (hV0 : V0 * V0ᴴ = P 0) (hV0' : V0ᴴ * V0 = 1)
    (hV4 : V4 * V4ᴴ = P4) (hV4' : V4ᴴ * V4 = 1) (m : Fin 4) :
    Cf V0 V4 τ * τ m * (Cf V0 V4 τ)ᴴ = blockOf (Rm m) := by
  have hV4P : V4ᴴ * P4 = V4ᴴ := by rw [← hV4, ← Matrix.mul_assoc, hV4', Matrix.one_mul]
  have hτV4 : τ m * V4 = 0 := by
    rw [← V4_P4 V4 hV4 hV4', ← Matrix.mul_assoc, F.hτP4, Matrix.zero_mul]
  have hV4τ : V4ᴴ * τ m = 0 := by rw [← hV4P, Matrix.mul_assoc, F.P4τ, Matrix.mul_zero]
  apply Cf_block V0 V4 F
  · intro i j
    rw [Matrix.mul_assoc (V0ᴴ) (τ i) (τ m), F.hττ, Matrix.mul_assoc (V0ᴴ) (τ (xr i m)) (τ j), F.hττ,
      W_tau_W V0 F hV0 hV0', Rm_cs]
    by_cases h : xr i m = j
    · subst h; simp [xr_self]
    · have hx : xr (xr i m) j ≠ 0 := fun h' => h ((xr_eq_zero _ _).mp h')
      simp [hx, h]
  · intro i
    rw [Matrix.mul_assoc (V0ᴴ * τ i) (τ m) V4, hτV4, Matrix.mul_zero]
  · intro j
    rw [hV4τ]; simp
  · rw [Matrix.mul_assoc, hτV4, Matrix.mul_zero, Rm_44]; simp

theorem phi_mul (hCs : (Cf V0 V4 τ)ᴴ * Cf V0 V4 τ = s) (X Y : Matrix n n ℂ) (hX : X * s = X) :
    Cf V0 V4 τ * (X * Y) * (Cf V0 V4 τ)ᴴ =
      (Cf V0 V4 τ * X * (Cf V0 V4 τ)ᴴ) * (Cf V0 V4 τ * Y * (Cf V0 V4 τ)ᴴ) := by
  calc Cf V0 V4 τ * (X * Y) * (Cf V0 V4 τ)ᴴ = Cf V0 V4 τ * (X * s * Y) * (Cf V0 V4 τ)ᴴ := by rw [hX]
    _ = _ := by rw [← hCs]; simp only [Matrix.mul_assoc]

end FrameMat2

/-! ## Alice's frame -/

theorem klein {R : Type} [Ring R] (H a b : R) (hHH : H * H = H) (hHa : H * a = a) (haH : a * H = a)
    (hHb : H * b = b) (hbH : b * H = b) (ha2 : a * a = H) (hb2 : b * b = H) (hab : a * b = b * a) :
    ∀ i j, (![H, a, b, a * b] : Fin 4 → R) i * ![H, a, b, a * b] j = ![H, a, b, a * b] (xr i j) := by
  have haa : ∀ x, a * (a * x) = H * x := fun x => by rw [← mul_assoc, ha2]
  have hbb : ∀ x, b * (b * x) = H * x := fun x => by rw [← mul_assoc, hb2]
  have hba : ∀ x, b * (a * x) = a * (b * x) := fun x => by rw [← mul_assoc, ← hab, mul_assoc]
  have hHa' : ∀ x, H * (a * x) = a * x := fun x => by rw [← mul_assoc, hHa]
  have hHb' : ∀ x, H * (b * x) = b * x := fun x => by rw [← mul_assoc, hHb]
  have hHH' : ∀ x, H * (H * x) = H * x := fun x => by rw [← mul_assoc, hHH]
  have hba2 : b * a = a * b := hab.symm
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [xr, mul_assoc, haa, hbb, hba, hHa', hHb', hHH', hHH, hHa, haH, hHb, hbH, ha2, hb2, hba2]

section AliceFrame

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem L_herm (H : Setup S Ω sA sB) (x : Fin 4) (c : Fin 5 → ℂ) (hc : ∀ a, star (c a) = c a) :
    (L S sA x c)ᴴ = L S sA x c := by
  unfold L; rw [conjTranspose_sum]; apply Finset.sum_congr rfl; intro a _
  rw [conjTranspose_smul, Ac_herm H, hc]

def HhA (S : SelfTestG5.QPR.Strategy G5) (sA : Matrix S.Alice S.Alice ℂ) : Matrix S.Alice S.Alice ℂ :=
  PP S sA 0 + PP S sA 1 + PP S sA 2 + PP S sA 3

def tauA (S : SelfTestG5.QPR.Strategy G5) (sA : Matrix S.Alice S.Alice ℂ) : Fin 4 → Matrix S.Alice S.Alice ℂ :=
  ![HhA S sA, L S sA 0 vrp, L S sA 1 wsp, L S sA 0 vrp * L S sA 1 wsp]

theorem HhA_L0 (H : Setup S Ω sA sB) : HhA S sA = L S sA 0 vH := (Hh_eq H).symm
theorem HhA_L1 (H : Setup S Ω sA sB) : HhA S sA = L S sA 1 wH := (Hh_eq1 H).symm

theorem PP_HhA (H : Setup S Ω sA sB) (j : Fin 4) :
    PP S sA j.castSucc * HhA S sA = PP S sA j.castSucc ∧ HhA S sA * PP S sA j.castSucc = PP S sA j.castSucc := by
  unfold HhA
  fin_cases j <;> constructor <;> simp [Matrix.add_mul, Matrix.mul_add, PP_mul H] <;> rfl

theorem PP4_HhA (H : Setup S Ω sA sB) : HhA S sA * PP S sA 4 = 0 := by
  unfold HhA; simp [Matrix.add_mul, PP_mul H]

theorem cs0 : (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 := rfl
theorem cs1 : (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 := rfl
theorem cs2 : (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 := rfl
theorem cs3 : (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 := rfl

theorem frameA (H : Setup S Ω sA sB) :
    Frame (fun i : Fin 4 => PP S sA i.castSucc) (PP S sA 4) (tauA S sA) sA := by
  have hHH : HhA S sA * HhA S sA = HhA S sA := by
    rw [HhA_L0 H]; exact L0m H _ _ _ (by intro a; fin_cases a <;> simp [vH])
  have hHa : HhA S sA * L S sA 0 vrp = L S sA 0 vrp := by
    rw [HhA_L0 H]; exact L0m H _ _ _ (by intro a; fin_cases a <;> simp [vH, vrp])
  have haH : L S sA 0 vrp * HhA S sA = L S sA 0 vrp := by
    rw [HhA_L0 H]; exact L0m H _ _ _ (by intro a; fin_cases a <;> simp [vH, vrp])
  have hHb : HhA S sA * L S sA 1 wsp = L S sA 1 wsp := by
    rw [HhA_L1 H]; exact L1m H _ _ _ (by intro a; fin_cases a <;> simp [wH, wsp])
  have hbH : L S sA 1 wsp * HhA S sA = L S sA 1 wsp := by
    rw [HhA_L1 H]; exact L1m H _ _ _ (by intro a; fin_cases a <;> simp [wH, wsp])
  have ha2 : L S sA 0 vrp * L S sA 0 vrp = HhA S sA := by
    rw [HhA_L0 H]; exact L0m H _ _ _ (by intro a; fin_cases a <;> simp [vH, vrp])
  have hb2 : L S sA 1 wsp * L S sA 1 wsp = HhA S sA := by
    rw [HhA_L1 H]; exact L1m H _ _ _ (by intro a; fin_cases a <;> simp [wH, wsp])
  have hab := rpsp_comm H
  have hP4a : L S sA 0 vrp * PP S sA 4 = 0 := by
    rw [PP4_L0, L0m H _ _ 0 (by intro a; fin_cases a <;> simp [vrp, Pi.single_apply]), L_zero']
  have hP4b : L S sA 1 wsp * PP S sA 4 = 0 := by
    rw [PP4_L1 H, L1m H _ _ 0 (by intro a; fin_cases a <;> simp [wsp, Pi.single_apply]), L_zero']
  obtain ⟨x0, x1, x2, x3, y0, y2, y1, y3⟩ := exch H
  refine ⟨?_, ?_, ?_, PP44 H, ?_, fun i => PP_herm H _, PP_herm H 4, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [PP_mul H]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Fin.castSucc_inj]
  · intro i; rw [PP_mul H]; have : (i.castSucc : Fin 5) ≠ 4 := by fin_cases i <;> decide
    simp [this]
  · intro i; rw [PP_mul H]; have : (4 : Fin 5) ≠ i.castSucc := by fin_cases i <;> decide
    simp [this]
  · have hs := PP_sum H
    rw [Fin.sum_univ_five] at hs
    simp only [Fin.sum_univ_four, cs0, cs1, cs2, cs3]
    exact hs
  · intro i; fin_cases i
    · show (HhA S sA)ᴴ = HhA S sA
      unfold HhA; simp only [conjTranspose_add, PP_herm H]
    · exact L_herm H 0 vrp (by intro a; fin_cases a <;> simp [vrp])
    · exact L_herm H 1 wsp (by intro a; fin_cases a <;> simp [wsp])
    · show (L S sA 0 vrp * L S sA 1 wsp)ᴴ = L S sA 0 vrp * L S sA 1 wsp
      rw [conjTranspose_mul, L_herm H 0 vrp (by intro a; fin_cases a <;> simp [vrp]),
        L_herm H 1 wsp (by intro a; fin_cases a <;> simp [wsp]), hab]
  · show HhA S sA = ∑ i : Fin 4, PP S sA i.castSucc
    simp only [Fin.sum_univ_four, cs0, cs1, cs2, cs3, HhA]
  · exact klein _ _ _ hHH hHa haH hHb hbH ha2 hb2 hab
  · intro i j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi with rfl | rfl | rfl | rfl
    · show HhA S sA * _ = PP S sA (xr j 0).castSucc * HhA S sA
      rw [xr_zero j, (PP_HhA H j).1, (PP_HhA H j).2]
    · rcases hj with rfl | rfl | rfl | rfl
      · show L S sA 0 vrp * PP S sA 0 = PP S sA 1 * L S sA 0 vrp; exact x0
      · show L S sA 0 vrp * PP S sA 1 = PP S sA 0 * L S sA 0 vrp; exact x1
      · show L S sA 0 vrp * PP S sA 2 = PP S sA 3 * L S sA 0 vrp; exact x2
      · show L S sA 0 vrp * PP S sA 3 = PP S sA 2 * L S sA 0 vrp; exact x3
    · rcases hj with rfl | rfl | rfl | rfl
      · show L S sA 1 wsp * PP S sA 0 = PP S sA 2 * L S sA 1 wsp; exact y0
      · show L S sA 1 wsp * PP S sA 1 = PP S sA 3 * L S sA 1 wsp; exact y1
      · show L S sA 1 wsp * PP S sA 2 = PP S sA 0 * L S sA 1 wsp; exact y2
      · show L S sA 1 wsp * PP S sA 3 = PP S sA 1 * L S sA 1 wsp; exact y3
    · rcases hj with rfl | rfl | rfl | rfl
      · show L S sA 0 vrp * L S sA 1 wsp * PP S sA 0 = PP S sA 3 * (L S sA 0 vrp * L S sA 1 wsp)
        rw [Matrix.mul_assoc, y0, ← Matrix.mul_assoc, x2, Matrix.mul_assoc]
      · show L S sA 0 vrp * L S sA 1 wsp * PP S sA 1 = PP S sA 2 * (L S sA 0 vrp * L S sA 1 wsp)
        rw [Matrix.mul_assoc, y1, ← Matrix.mul_assoc, x3, Matrix.mul_assoc]
      · show L S sA 0 vrp * L S sA 1 wsp * PP S sA 2 = PP S sA 1 * (L S sA 0 vrp * L S sA 1 wsp)
        rw [Matrix.mul_assoc, y2, ← Matrix.mul_assoc, x0, Matrix.mul_assoc]
      · show L S sA 0 vrp * L S sA 1 wsp * PP S sA 3 = PP S sA 0 * (L S sA 0 vrp * L S sA 1 wsp)
        rw [Matrix.mul_assoc, y3, ← Matrix.mul_assoc, x1, Matrix.mul_assoc]
  · intro i; fin_cases i
    · exact PP4_HhA H
    · exact hP4a
    · exact hP4b
    · show L S sA 0 vrp * L S sA 1 wsp * PP S sA 4 = 0
      rw [Matrix.mul_assoc, hP4b, Matrix.mul_zero]

end AliceFrame

/-! ## blockOf algebra -/

theorem blk_mul {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : BlockDiag A) :
    (blockOf A : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) * blockOf B = blockOf (A * B) := by
  apply blockOf_mul
  · ext i j
    simp only [mul_apply, submatrix_apply, Fin.sum_univ_castSucc]
    have : A i.castSucc (Fin.last 4) = 0 := hA.1 i
    rw [this, zero_mul, add_zero]
  · simp only [mul_apply, Fin.sum_univ_castSucc]
    have : ∀ k : Fin 4, A 4 k.castSucc = 0 := hA.2
    simp only [this, zero_mul, Finset.sum_const_zero, zero_add]; rfl

theorem blk_smul {κ ν : Type} [DecidableEq κ] [DecidableEq ν] (c : ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ) :
    (blockOf (c • A) : Matrix ((Fin 4 × κ) ⊕ ν) ((Fin 4 × κ) ⊕ ν) ℂ) = c • blockOf A := by
  ext p q; rcases p with ⟨i, a⟩ | l <;> rcases q with ⟨j, b⟩ | l' <;> simp [blockOf, mul_assoc, smul_smul]

theorem bd_single (i : Fin 5) : BlockDiag (Matrix.single i i (1 : ℂ)) := by
  constructor <;> intro t <;> fin_cases t <;> fin_cases i <;> simp [Matrix.single_apply] <;> decide

theorem bd_Rm (m : Fin 4) : BlockDiag (Rm m) := by
  constructor <;> intro t <;> simp [Rm, Fin.castSucc]

theorem bd_add (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : BlockDiag A) (hB : BlockDiag B) : BlockDiag (A + B) := by
  have hA1 : ∀ i : Fin 4, A i.castSucc 4 = 0 := hA.1
  have hA2 : ∀ i : Fin 4, A 4 i.castSucc = 0 := hA.2
  have hB1 : ∀ i : Fin 4, B i.castSucc 4 = 0 := hB.1
  have hB2 : ∀ i : Fin 4, B 4 i.castSucc = 0 := hB.2
  exact ⟨fun i => by show (A + B) i.castSucc 4 = 0; simp [hA1 i, hB1 i],
    fun i => by show (A + B) 4 i.castSucc = 0; simp [hA2 i, hB2 i]⟩

theorem bd_mul (A B : Matrix (Fin 5) (Fin 5) ℂ) (hA : BlockDiag A) (hB : BlockDiag B) : BlockDiag (A * B) := by
  have hA1 : ∀ i : Fin 4, A i.castSucc 4 = 0 := hA.1
  have hA2 : ∀ i : Fin 4, A 4 i.castSucc = 0 := hA.2
  have hB1 : ∀ i : Fin 4, B i.castSucc 4 = 0 := hB.1
  have hB2 : ∀ i : Fin 4, B 4 i.castSucc = 0 := hB.2
  constructor
  · intro i; show (A * B) i.castSucc 4 = 0
    rw [mul_apply, Fin.sum_univ_castSucc]
    simp only [hB1, mul_zero, Finset.sum_const_zero, zero_add]
    exact mul_eq_zero_of_left (hA1 i) _
  · intro i; show (A * B) 4 i.castSucc = 0
    rw [mul_apply, Fin.sum_univ_castSucc]
    simp only [hA2, zero_mul, Finset.sum_const_zero, zero_add]
    exact mul_eq_zero_of_right _ (hB2 i)

section KnownA

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

/-- Generic evaluation of `Φ(½(Π + σ T Π))`. -/
theorem phi_pair {k l : ℕ} (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) S.Alice ℂ) (hCs : Cᴴ * C = sA)
    (T Pp : Matrix S.Alice S.Alice ℂ) (hTs : T * sA = T) (Pp5 Tm : Matrix (Fin 5) (Fin 5) ℂ)
    (hP : C * Pp * Cᴴ = blockOf Pp5) (hT : C * T * Cᴴ = blockOf Tm) (hTbd : BlockDiag Tm) (σ : ℂ) :
    C * ((1 / 2 : ℂ) • (Pp + σ • (T * Pp))) * Cᴴ = blockOf ((1 / 2 : ℂ) • (Pp5 + σ • (Tm * Pp5))) := by
  have hm : C * (T * Pp) * Cᴴ = C * T * Cᴴ * (C * Pp * Cᴴ) := by
    calc C * (T * Pp) * Cᴴ = C * (T * sA * Pp) * Cᴴ := by rw [hTs]
      _ = _ := by rw [← hCs]; simp only [Matrix.mul_assoc]
  rw [blk_smul, blockOf_add, blk_smul, ← blk_mul _ _ hTbd, ← hT, ← hP, ← hm]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

theorem phi_pair2 {k l : ℕ} (C : Matrix ((Fin 4 × Fin k) ⊕ Fin l) S.Alice ℂ) (hCs : Cᴴ * C = sA)
    (T1 T2 Pp : Matrix S.Alice S.Alice ℂ) (hPs : Pp * sA = Pp) (hT1s : T1 * sA = T1)
    (Pp5 Tm1 Tm2 : Matrix (Fin 5) (Fin 5) ℂ)
    (hP : C * Pp * Cᴴ = blockOf Pp5) (hT1 : C * T1 * Cᴴ = blockOf Tm1) (hT2 : C * T2 * Cᴴ = blockOf Tm2)
    (hPbd : BlockDiag Pp5) (hT1bd : BlockDiag Tm1) (σ : ℂ) :
    C * ((1 / 2 : ℂ) • (Pp + σ • (Pp * (T1 * T2)))) * Cᴴ =
      blockOf ((1 / 2 : ℂ) • (Pp5 + σ • (Pp5 * (Tm1 * Tm2)))) := by
  have hm : C * (Pp * (T1 * T2)) * Cᴴ = C * Pp * Cᴴ * ((C * T1 * Cᴴ) * (C * T2 * Cᴴ)) := by
    calc C * (Pp * (T1 * T2)) * Cᴴ = C * (Pp * sA * (T1 * sA * T2)) * Cᴴ := by rw [hPs, hT1s]
      _ = _ := by rw [← hCs]; simp only [Matrix.mul_assoc]
  rw [blk_smul, blockOf_add, blk_smul, ← blk_mul _ _ hPbd, ← blk_mul _ _ hT1bd, ← hT1, ← hT2, ← hP, ← hm]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

end KnownA

section OpIds

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem PP2_L0a (H : Setup S Ω sA sB) : PP S sA 0 + PP S sA 1 = L S sA 0 (Pi.single 0 1 + Pi.single 1 1) := by
  rw [← e0a H, L_single 0 0, L_single 0 1, L_add]
theorem PP2_L0b (H : Setup S Ω sA sB) : PP S sA 2 + PP S sA 3 = L S sA 0 (Pi.single 2 1 + Pi.single 3 1) := by
  rw [← e0b H, L_single 0 2, L_single 0 3, L_add]
theorem PP2_L1a (H : Setup S Ω sA sB) : PP S sA 0 + PP S sA 2 = L S sA 1 (Pi.single 1 1 + Pi.single 2 1) := by
  rw [← e1a H, L_single 1 1, L_single 1 2, L_add]
theorem PP2_L1b (H : Setup S Ω sA sB) : PP S sA 1 + PP S sA 3 = L S sA 1 (Pi.single 3 1 + Pi.single 4 1) := by
  rw [← e1b H, L_single 1 3, L_single 1 4, L_add]

theorem opid (H : Setup S Ω sA sB) (x : Fin 4) (hx : x = 0 ∨ x = 1) (v d : Fin 5 → ℂ) (σ : ℂ) (a : Fin 5)
    (h : ∀ t, (1 / 2 : ℂ) * (d t + σ * (v t * d t)) = (Pi.single a (1 : ℂ) : Fin 5 → ℂ) t) :
    (1 / 2 : ℂ) • (L S sA x d + σ • (L S sA x v * L S sA x d)) = Ac S sA x a := by
  have hm : L S sA x v * L S sA x d = L S sA x (fun t => v t * d t) := by
    rcases hx with rfl | rfl
    · exact L_mul 0 (pvm0 H) v d
    · exact L_mul 1 (pvm1 H) v d
  rw [hm, L_smul, L_add, L_smul, L_single x a]
  apply L_ext; funext t; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; exact h t

/-- `A₂₀ = (P₁+P₂) C₂`, `A₃₀ = (P₀+P₃) C₂`. -/
theorem A20_C2 (H : Setup S Ω sA sB) : Ac S sA 2 0 = (PP S sA 1 + PP S sA 2) * C2m S sA := by
  have t3 := tab H 2 0 2 {1, 4} _ (agr_sC H (agrC2 H) (by decide)) (sC_right H _ (C2_right H)) (by decide)
  have t4 := tab H 2 1 2 {0, 2, 3} _ (agrC2 H) (C2_right H) (by decide)
  rw [Matrix.mul_sub, Ac_right H, sub_eq_zero] at t3
  rw [← e2a H, Matrix.add_mul, t4, add_zero, ← t3]

theorem A30_C2 (H : Setup S Ω sA sB) : Ac S sA 3 0 = (PP S sA 0 + PP S sA 3) * C2m S sA := by
  have t7 := tab H 3 0 2 {1, 4} _ (agr_sC H (agrC2 H) (by decide)) (sC_right H _ (C2_right H)) (by decide)
  have t8 := tab H 3 1 2 {0, 2, 3} _ (agrC2 H) (C2_right H) (by decide)
  rw [Matrix.mul_sub, Ac_right H, sub_eq_zero] at t7
  rw [← e3a H, Matrix.add_mul, t8, add_zero, ← t7]

theorem opid23 (H : Setup S Ω sA sB) (Pp : Matrix S.Alice S.Alice ℂ) (A0 A1 : Matrix S.Alice S.Alice ℂ)
    (hA0 : A0 = Pp * C2m S sA) (hsum : A0 + A1 = Pp) (hPH : Pp * L S sA 0 vH = Pp) :
    A0 = (1 / 2 : ℂ) • (Pp + (-1 : ℂ) • (Pp * (L S sA 0 vrp * L S sA 1 wsp))) ∧
    A1 = (1 / 2 : ℂ) • (Pp + (1 : ℂ) • (Pp * (L S sA 0 vrp * L S sA 1 wsp))) := by
  have h2 : A0 + A0 = Pp - Pp * (L S sA 0 vrp * L S sA 1 wsp) := by
    calc A0 + A0 = Pp * (C2m S sA + C2m S sA) := by rw [hA0, Matrix.mul_add]
      _ = (Pp * L S sA 0 vH) * (C2m S sA + C2m S sA) := by rw [hPH]
      _ = Pp * (L S sA 0 vH * C2m S sA + L S sA 0 vH * C2m S sA) := by
          rw [Matrix.mul_assoc, Matrix.mul_add]
      _ = Pp * (L S sA 0 vH - L S sA 0 vrp * L S sA 1 wsp) := by rw [HC2 H]
      _ = Pp - Pp * (L S sA 0 vrp * L S sA 1 wsp) := by rw [Matrix.mul_sub, hPH]
  have hA0' : A0 = (1 / 2 : ℂ) • (Pp + (-1 : ℂ) • (Pp * (L S sA 0 vrp * L S sA 1 wsp))) := by
    apply half_cancel
    rw [h2, ← two_smul ℂ ((1 / 2 : ℂ) • _), smul_smul]; norm_num; rw [sub_eq_add_neg]
  refine ⟨hA0', ?_⟩
  have : A1 = Pp - A0 := by rw [← hsum]; abel
  rw [this, hA0']
  ext i j; simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]; ring

end OpIds

/-! ## Numerics for the known effects -/

theorem numK (x : Fin 4) (a : Fin 5) (Pp5 Tm : Matrix (Fin 5) (Fin 5) ℂ) (σ : ℂ)
    (h : ∀ i j, (1 / 2 : ℂ) * (Pp5 i j + σ * ∑ k, Tm i k * Pp5 k j) = (1 / 2 : ℂ) * (AIm x a i j : ℂ)) :
    (1 / 2 : ℂ) • (Pp5 + σ • (Tm * Pp5)) = Astar x a := by
  rw [Astar_int]; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, mul_apply, map_apply, smul_eq_mul]
  exact h i j

theorem numK2 (x : Fin 4) (a : Fin 5) (Pp5 T1 T2 : Matrix (Fin 5) (Fin 5) ℂ) (σ : ℂ)
    (h : ∀ i j, (1 / 2 : ℂ) * (Pp5 i j + σ * ∑ k, Pp5 i k * ∑ m, T1 k m * T2 m j) =
      (1 / 2 : ℂ) * (AIm x a i j : ℂ)) :
    (1 / 2 : ℂ) • (Pp5 + σ • (Pp5 * (T1 * T2))) = Astar x a := by
  rw [Astar_int]; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, mul_apply, map_apply, smul_eq_mul]
  exact h i j

theorem num_A00 : (1 / 2 : ℂ) • ((Matrix.single 0 0 1 + Matrix.single 1 1 1) + (-1 : ℂ) • (Rm 1 *
    (Matrix.single 0 0 1 + Matrix.single 1 1 1))) = Astar 0 0 := by
  apply numK; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A01 : (1 / 2 : ℂ) • ((Matrix.single 0 0 1 + Matrix.single 1 1 1) + (1 : ℂ) • (Rm 1 *
    (Matrix.single 0 0 1 + Matrix.single 1 1 1))) = Astar 0 1 := by
  apply numK; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A02 : (1 / 2 : ℂ) • ((Matrix.single 2 2 1 + Matrix.single 3 3 1) + (-1 : ℂ) • (Rm 1 *
    (Matrix.single 2 2 1 + Matrix.single 3 3 1))) = Astar 0 2 := by
  apply numK; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A03 : (1 / 2 : ℂ) • ((Matrix.single 2 2 1 + Matrix.single 3 3 1) + (1 : ℂ) • (Rm 1 *
    (Matrix.single 2 2 1 + Matrix.single 3 3 1))) = Astar 0 3 := by
  apply numK; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A11 : (1 / 2 : ℂ) • ((Matrix.single 0 0 1 + Matrix.single 2 2 1) + (-1 : ℂ) • (Rm 2 *
    (Matrix.single 0 0 1 + Matrix.single 2 2 1))) = Astar 1 1 := by
  apply numK; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A12 : (1 / 2 : ℂ) • ((Matrix.single 0 0 1 + Matrix.single 2 2 1) + (1 : ℂ) • (Rm 2 *
    (Matrix.single 0 0 1 + Matrix.single 2 2 1))) = Astar 1 2 := by
  apply numK; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A13 : (1 / 2 : ℂ) • ((Matrix.single 1 1 1 + Matrix.single 3 3 1) + (-1 : ℂ) • (Rm 2 *
    (Matrix.single 1 1 1 + Matrix.single 3 3 1))) = Astar 1 3 := by
  apply numK; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A14 : (1 / 2 : ℂ) • ((Matrix.single 1 1 1 + Matrix.single 3 3 1) + (1 : ℂ) • (Rm 2 *
    (Matrix.single 1 1 1 + Matrix.single 3 3 1))) = Astar 1 4 := by
  apply numK; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A20 : (1 / 2 : ℂ) • ((Matrix.single 1 1 1 + Matrix.single 2 2 1) + (-1 : ℂ) • ((Matrix.single 1 1 1 + Matrix.single 2 2 1) * (Rm 1 * Rm 2))) =
    Astar 2 0 := by
  apply numK2; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A21 : (1 / 2 : ℂ) • ((Matrix.single 1 1 1 + Matrix.single 2 2 1) + (1 : ℂ) • ((Matrix.single 1 1 1 + Matrix.single 2 2 1) * (Rm 1 * Rm 2))) =
    Astar 2 1 := by
  apply numK2; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A30 : (1 / 2 : ℂ) • ((Matrix.single 0 0 1 + Matrix.single 3 3 1) + (-1 : ℂ) • ((Matrix.single 0 0 1 + Matrix.single 3 3 1) * (Rm 1 * Rm 2))) =
    Astar 3 0 := by
  apply numK2; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A31 : (1 / 2 : ℂ) • ((Matrix.single 0 0 1 + Matrix.single 3 3 1) + (1 : ℂ) • ((Matrix.single 0 0 1 + Matrix.single 3 3 1) * (Rm 1 * Rm 2))) =
    Astar 3 1 := by
  apply numK2; intro i j
  fin_cases i <;> fin_cases j <;> simp [Rm, xr, Matrix.single_apply, Fin.sum_univ_five, AIm, aZ, mAZ] <;> norm_num

theorem num_A04 : Astar 0 4 = Matrix.single 4 4 1 := by
  rw [Astar_int]; ext i j; fin_cases i <;> fin_cases j <;> simp [AIm, aZ, mAZ, Matrix.single_apply]
theorem num_A10 : Astar 1 0 = Matrix.single 4 4 1 := by
  rw [Astar_int]; ext i j; fin_cases i <;> fin_cases j <;> simp [AIm, aZ, mAZ, Matrix.single_apply]

section KnownA2

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem knownA (H : Setup S Ω sA sB) {k l : ℕ} (V0 : Matrix S.Alice (Fin k) ℂ) (V4 : Matrix S.Alice (Fin l) ℂ)
    (hV0 : V0 * V0ᴴ = PP S sA 0) (hV0' : V0ᴴ * V0 = 1) (hV4 : V4 * V4ᴴ = PP S sA 4) (hV4' : V4ᴴ * V4 = 1)
    (x : Fin 4) (a : Fin 5) (hxa : x.val ≤ 1 ∨ a.val ≤ 1) :
    Cf V0 V4 (tauA S sA) * Ac S sA x a * (Cf V0 V4 (tauA S sA))ᴴ = blockOf (Astar x a) := by
  have F := frameA H
  have hV0c : V0 * V0ᴴ = (fun i : Fin 4 => PP S sA i.castSucc) 0 := by
    show V0 * V0ᴴ = PP S sA (Fin.castSucc 0); rw [cs0]; exact hV0
  have hCs := Cf_s V0 V4 F hV0c hV0' hV4 hV4'
  have hP0 := phi_P V0 V4 F hV0c hV0' hV4 hV4' 0
  have hP1 := phi_P V0 V4 F hV0c hV0' hV4 hV4' 1
  have hP2 := phi_P V0 V4 F hV0c hV0' hV4 hV4' 2
  have hP3 := phi_P V0 V4 F hV0c hV0' hV4 hV4' 3
  simp only [cs0, cs1, cs2, cs3] at hP0 hP1 hP2 hP3
  have hP4 := phi_P4 V0 V4 F hV0c hV0' hV4 hV4'
  have hrp : Cf V0 V4 (tauA S sA) * L S sA 0 vrp * (Cf V0 V4 (tauA S sA))ᴴ = blockOf (Rm 1) :=
    phi_tau V0 V4 F hV0c hV0' hV4 hV4' 1
  have hsp : Cf V0 V4 (tauA S sA) * L S sA 1 wsp * (Cf V0 V4 (tauA S sA))ᴴ = blockOf (Rm 2) :=
    phi_tau V0 V4 F hV0c hV0' hV4 hV4' 2
  have hp01 : Cf V0 V4 (tauA S sA) * (PP S sA 0 + PP S sA 1) * (Cf V0 V4 (tauA S sA))ᴴ =
      blockOf (Matrix.single 0 0 1 + Matrix.single 1 1 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, hP0, hP1, coordProj_eq, coordProj_eq, blockOf_add]
  have hp23 : Cf V0 V4 (tauA S sA) * (PP S sA 2 + PP S sA 3) * (Cf V0 V4 (tauA S sA))ᴴ =
      blockOf (Matrix.single 2 2 1 + Matrix.single 3 3 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, hP2, hP3, coordProj_eq, coordProj_eq, blockOf_add]
  have hp02 : Cf V0 V4 (tauA S sA) * (PP S sA 0 + PP S sA 2) * (Cf V0 V4 (tauA S sA))ᴴ =
      blockOf (Matrix.single 0 0 1 + Matrix.single 2 2 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, hP0, hP2, coordProj_eq, coordProj_eq, blockOf_add]
  have hp13 : Cf V0 V4 (tauA S sA) * (PP S sA 1 + PP S sA 3) * (Cf V0 V4 (tauA S sA))ᴴ =
      blockOf (Matrix.single 1 1 1 + Matrix.single 3 3 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, hP1, hP3, coordProj_eq, coordProj_eq, blockOf_add]
  have hp12 : Cf V0 V4 (tauA S sA) * (PP S sA 1 + PP S sA 2) * (Cf V0 V4 (tauA S sA))ᴴ =
      blockOf (Matrix.single 1 1 1 + Matrix.single 2 2 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, hP1, hP2, coordProj_eq, coordProj_eq, blockOf_add]
  have hp03 : Cf V0 V4 (tauA S sA) * (PP S sA 0 + PP S sA 3) * (Cf V0 V4 (tauA S sA))ᴴ =
      blockOf (Matrix.single 0 0 1 + Matrix.single 3 3 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, hP0, hP3, coordProj_eq, coordProj_eq, blockOf_add]

  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by fin_cases a <;> simp
  have hRm1 : L S sA 0 vrp * sA = L S sA 0 vrp := L_right H 0 vrp
  have hRm2 : L S sA 1 wsp * sA = L S sA 1 wsp := L_right H 1 wsp
  have bd01 := bd_add _ _ (bd_single 0) (bd_single 1)
  rcases hx with rfl | rfl | rfl | rfl
  · rcases ha with rfl | rfl | rfl | rfl | rfl
    · rw [← opid H 0 (Or.inl rfl) vrp (Pi.single 0 1 + Pi.single 1 1) (-1) 0
          (by intro t; fin_cases t <;> simp [vrp, Pi.single_apply] <;> norm_num), ← PP2_L0a H,
        phi_pair _ hCs _ _ hRm1 _ _ hp01 hrp (bd_Rm 1) (-1), num_A00]
    · rw [← opid H 0 (Or.inl rfl) vrp (Pi.single 0 1 + Pi.single 1 1) (1) 1
          (by intro t; fin_cases t <;> simp [vrp, Pi.single_apply] <;> norm_num), ← PP2_L0a H,
        phi_pair _ hCs _ _ hRm1 _ _ hp01 hrp (bd_Rm 1) (1), num_A01]
    · rw [← opid H 0 (Or.inl rfl) vrp (Pi.single 2 1 + Pi.single 3 1) (-1) 2
          (by intro t; fin_cases t <;> simp [vrp, Pi.single_apply] <;> norm_num), ← PP2_L0b H,
        phi_pair _ hCs _ _ hRm1 _ _ hp23 hrp (bd_Rm 1) (-1), num_A02]
    · rw [← opid H 0 (Or.inl rfl) vrp (Pi.single 2 1 + Pi.single 3 1) (1) 3
          (by intro t; fin_cases t <;> simp [vrp, Pi.single_apply] <;> norm_num), ← PP2_L0b H,
        phi_pair _ hCs _ _ hRm1 _ _ hp23 hrp (bd_Rm 1) (1), num_A03]
    · rw [show Ac S sA 0 4 = PP S sA 4 from rfl, hP4, coordProj_eq, num_A04]
  · rcases ha with rfl | rfl | rfl | rfl | rfl
    · rw [e10 H, hP4, coordProj_eq, num_A10]
    · rw [← opid H 1 (Or.inr rfl) wsp (Pi.single 1 1 + Pi.single 2 1) (-1) 1
          (by intro t; fin_cases t <;> simp [wsp, Pi.single_apply] <;> norm_num), ← PP2_L1a H,
        phi_pair _ hCs _ _ hRm2 _ _ hp02 hsp (bd_Rm 2) (-1), num_A11]
    · rw [← opid H 1 (Or.inr rfl) wsp (Pi.single 1 1 + Pi.single 2 1) (1) 2
          (by intro t; fin_cases t <;> simp [wsp, Pi.single_apply] <;> norm_num), ← PP2_L1a H,
        phi_pair _ hCs _ _ hRm2 _ _ hp02 hsp (bd_Rm 2) (1), num_A12]
    · rw [← opid H 1 (Or.inr rfl) wsp (Pi.single 3 1 + Pi.single 4 1) (-1) 3
          (by intro t; fin_cases t <;> simp [wsp, Pi.single_apply] <;> norm_num), ← PP2_L1b H,
        phi_pair _ hCs _ _ hRm2 _ _ hp13 hsp (bd_Rm 2) (-1), num_A13]
    · rw [← opid H 1 (Or.inr rfl) wsp (Pi.single 3 1 + Pi.single 4 1) (1) 4
          (by intro t; fin_cases t <;> simp [wsp, Pi.single_apply] <;> norm_num), ← PP2_L1b H,
        phi_pair _ hCs _ _ hRm2 _ _ hp13 hsp (bd_Rm 2) (1), num_A14]
  · have hPH : (PP S sA 1 + PP S sA 2) * L S sA 0 vH = PP S sA 1 + PP S sA 2 := by
      rw [Hh_eq H]; exact PPsum_mul H 1 2 (by decide) (by decide) (by decide)
    have hPs : (PP S sA 1 + PP S sA 2) * sA = PP S sA 1 + PP S sA 2 := by
      rw [Matrix.add_mul, PP_right H, PP_right H]
    obtain ⟨o0, o1⟩ := opid23 H _ _ _ (A20_C2 H) (e2a H) hPH
    have bdp := bd_add _ _ (bd_single 1) (bd_single 2)
    rcases ha with rfl | rfl | h | h | h
    · rw [o0, phi_pair2 _ hCs _ _ _ hPs hRm1 _ _ _ hp12 hrp hsp bdp (bd_Rm 1) (-1), num_A20]
    · rw [o1, phi_pair2 _ hCs _ _ _ hPs hRm1 _ _ _ hp12 hrp hsp bdp (bd_Rm 1) (1), num_A21]
    all_goals (subst h; simp at hxa)
  · have hPH : (PP S sA 0 + PP S sA 3) * L S sA 0 vH = PP S sA 0 + PP S sA 3 := by
      rw [Hh_eq H]; exact PPsum_mul H 0 3 (by decide) (by decide) (by decide)
    have hPs : (PP S sA 0 + PP S sA 3) * sA = PP S sA 0 + PP S sA 3 := by
      rw [Matrix.add_mul, PP_right H, PP_right H]
    obtain ⟨o0, o1⟩ := opid23 H _ _ _ (A30_C2 H) (e3a H) hPH
    have bdp := bd_add _ _ (bd_single 0) (bd_single 3)
    rcases ha with rfl | rfl | h | h | h
    · rw [o0, phi_pair2 _ hCs _ _ _ hPs hRm1 _ _ _ hp03 hrp hsp bdp (bd_Rm 1) (-1), num_A30]
    · rw [o1, phi_pair2 _ hCs _ _ _ hPs hRm1 _ _ _ hp03 hrp hsp bdp (bd_Rm 1) (1), num_A31]
    all_goals (subst h; simp at hxa)

end KnownA2

/-! ## Bob's frame (by transfer) -/

section BobFrame

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

def HhB (S : SelfTestG5.QPR.Strategy G5) (sB : Matrix S.Bob S.Bob ℂ) : Matrix S.Bob S.Bob ℂ :=
  Bc S sB 0 0 + Bc S sB 0 1 + Bc S sB 0 2 + Bc S sB 0 3
def rB (S : SelfTestG5.QPR.Strategy G5) (sB : Matrix S.Bob S.Bob ℂ) : Matrix S.Bob S.Bob ℂ :=
  sB - Bc S sB 0 4 - BS S sB 2 {0, 4} - BS S sB 2 {0, 4}
def sBp (S : SelfTestG5.QPR.Strategy G5) (sB : Matrix S.Bob S.Bob ℂ) : Matrix S.Bob S.Bob ℂ :=
  BS S sB 2 {0, 1} + BS S sB 2 {0, 1} - sB + Bc S sB 0 4
def tauB (S : SelfTestG5.QPR.Strategy G5) (sB : Matrix S.Bob S.Bob ℂ) : Fin 4 → Matrix S.Bob S.Bob ℂ :=
  ![HhB S sB, rB S sB, sBp S sB, sBp S sB * rB S sB]

theorem agr_rB (H : Setup S Ω sA sB) : Agr Ω (L S sA 0 vrp) (rB S sB) := by
  rw [hrp_rep H, rB]
  have hF := ag H 0 2 {0, 2} {0, 4} (by decide)
  exact agr_sub (agr_sub (agr_sub (agr_s H) (agrP H 4)) hF) hF

theorem agr_sBp (H : Setup S Ω sA sB) : Agr Ω (L S sA 1 wsp) (sBp S sB) := by
  rw [hsp_rep H, sBp]
  have hG := ag H 1 2 {2, 4} {0, 1} (by decide)
  exact agr_add (agr_sub (agr_add hG hG) (agr_s H)) (agrP H 4)

theorem agr_HhB (H : Setup S Ω sA sB) : Agr Ω (HhA S sA) (HhB S sB) := by
  unfold HhA HhB
  exact agr_add (agr_add (agr_add (agrP H 0) (agrP H 1)) (agrP H 2)) (agrP H 3)

theorem agr_tau (H : Setup S Ω sA sB) (i : Fin 4) : Agr Ω (tauA S sA i) (tauB S sB i) := by
  fin_cases i
  · exact agr_HhB H
  · exact agr_rB H
  · exact agr_sBp H
  · exact agr_mul (agr_rB H) (agr_sBp H)

theorem Bc0_right (H : Setup S Ω sA sB) (i : Fin 5) : Bc S sB 0 i * sB = Bc S sB 0 i := Bc_right H 0 i
theorem rB_right (H : Setup S Ω sA sB) : rB S sB * sB = rB S sB := by
  unfold rB; simp only [Matrix.sub_mul, sB_idem H, Bc_right H, BS_right H]
theorem sBp_right (H : Setup S Ω sA sB) : sBp S sB * sB = sBp S sB := by
  unfold sBp; simp only [Matrix.sub_mul, Matrix.add_mul, sB_idem H, Bc_right H, BS_right H]
theorem HhB_right (H : Setup S Ω sA sB) : HhB S sB * sB = HhB S sB := by
  unfold HhB; simp only [Matrix.add_mul, Bc_right H]
theorem tauB_right (H : Setup S Ω sA sB) (i : Fin 4) : tauB S sB i * sB = tauB S sB i := by
  fin_cases i
  · exact HhB_right H
  · exact rB_right H
  · exact sBp_right H
  · show sBp S sB * rB S sB * sB = sBp S sB * rB S sB
    rw [Matrix.mul_assoc, rB_right H]

/-- Bob identities by transfer: two Bob operators agreeing with one Alice operator coincide. -/
theorem bob_eq (H : Setup S Ω sA sB) {X X' : Matrix S.Alice S.Alice ℂ} {Y Y' : Matrix S.Bob S.Bob ℂ}
    (h1 : Agr Ω X Y) (h2 : Agr Ω X' Y') (hX : X = X') (hY : Y * sB = Y) (hY' : Y' * sB = Y') : Y = Y' := by
  rw [hX] at h1; exact eqB_of_agr H h1 h2 hY hY'

theorem alice_klein (H : Setup S Ω sA sB) :
    HhA S sA * HhA S sA = HhA S sA ∧ HhA S sA * L S sA 0 vrp = L S sA 0 vrp ∧
    L S sA 0 vrp * HhA S sA = L S sA 0 vrp ∧ HhA S sA * L S sA 1 wsp = L S sA 1 wsp ∧
    L S sA 1 wsp * HhA S sA = L S sA 1 wsp ∧ L S sA 0 vrp * L S sA 0 vrp = HhA S sA ∧
    L S sA 1 wsp * L S sA 1 wsp = HhA S sA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [HhA_L0 H]; exact L0m H _ _ _ (by intro a; fin_cases a <;> simp [vH])
  · rw [HhA_L0 H]; exact L0m H _ _ _ (by intro a; fin_cases a <;> simp [vH, vrp])
  · rw [HhA_L0 H]; exact L0m H _ _ _ (by intro a; fin_cases a <;> simp [vH, vrp])
  · rw [HhA_L1 H]; exact L1m H _ _ _ (by intro a; fin_cases a <;> simp [wH, wsp])
  · rw [HhA_L1 H]; exact L1m H _ _ _ (by intro a; fin_cases a <;> simp [wH, wsp])
  · rw [HhA_L0 H]; exact L0m H _ _ _ (by intro a; fin_cases a <;> simp [vH, vrp])
  · rw [HhA_L1 H]; exact L1m H _ _ _ (by intro a; fin_cases a <;> simp [wH, wsp])

theorem frameB (H : Setup S Ω sA sB) :
    Frame (fun i : Fin 4 => Bc S sB 0 i.castSucc) (Bc S sB 0 4) (tauB S sB) sB := by
  have FA := frameA H
  obtain ⟨aHH, aHa, aaH, aHb, abH, aa2, ab2⟩ := alice_klein H
  have aab := rpsp_comm H
  have gH := agr_HhB H
  have gr := agr_rB H
  have gs := agr_sBp H
  have mR : ∀ (Y Y' : Matrix S.Bob S.Bob ℂ), Y' * sB = Y' → (Y * Y') * sB = Y * Y' := by
    intro Y Y' hY'; rw [Matrix.mul_assoc, hY']
  have hHH : HhB S sB * HhB S sB = HhB S sB :=
    bob_eq H (agr_mul gH gH) gH aHH (mR _ _ (HhB_right H)) (HhB_right H)
  have hHa : HhB S sB * rB S sB = rB S sB :=
    bob_eq H (agr_mul gr gH) gr aaH (mR _ _ (rB_right H)) (rB_right H)
  have haH : rB S sB * HhB S sB = rB S sB :=
    bob_eq H (agr_mul gH gr) gr aHa (mR _ _ (HhB_right H)) (rB_right H)
  have hHb : HhB S sB * sBp S sB = sBp S sB :=
    bob_eq H (agr_mul gs gH) gs abH (mR _ _ (sBp_right H)) (sBp_right H)
  have hbH : sBp S sB * HhB S sB = sBp S sB :=
    bob_eq H (agr_mul gH gs) gs aHb (mR _ _ (HhB_right H)) (sBp_right H)
  have ha2 : rB S sB * rB S sB = HhB S sB :=
    bob_eq H (agr_mul gr gr) gH aa2 (mR _ _ (rB_right H)) (HhB_right H)
  have hb2 : sBp S sB * sBp S sB = HhB S sB :=
    bob_eq H (agr_mul gs gs) gH ab2 (mR _ _ (sBp_right H)) (HhB_right H)
  have hab : rB S sB * sBp S sB = sBp S sB * rB S sB :=
    bob_eq H (agr_mul gs gr) (agr_mul gr gs) aab.symm (mR _ _ (sBp_right H)) (mR _ _ (rB_right H))
  have hτe : tauB S sB = ![HhB S sB, rB S sB, sBp S sB, rB S sB * sBp S sB] := by
    rw [tauB, hab]
  have hQ : ∀ i j : Fin 5, Bc S sB 0 i * Bc S sB 0 j = if i = j then Bc S sB 0 i else 0 := pvmQ H
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i => Bc_herm H 0 _, Bc_herm H 0 4, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hQ]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Fin.castSucc_inj]
  · intro i; rw [hQ]; have : (i.castSucc : Fin 5) ≠ 4 := by fin_cases i <;> decide
    simp [this]
  · intro i; rw [hQ]; have : (4 : Fin 5) ≠ i.castSucc := by fin_cases i <;> decide
    simp [this]
  · have := hQ 4 4; simpa using this
  · have hs := Bc_sum H 0
    rw [Fin.sum_univ_five] at hs
    simp only [Fin.sum_univ_four, cs0, cs1, cs2, cs3]
    exact hs
  · have hrBH : (rB S sB)ᴴ = rB S sB := by
      unfold rB; simp only [conjTranspose_sub, sB_herm H, Bc_herm H, BS_herm H]
    have hsBH : (sBp S sB)ᴴ = sBp S sB := by
      unfold sBp; simp only [conjTranspose_sub, conjTranspose_add, sB_herm H, Bc_herm H, BS_herm H]
    intro i; fin_cases i
    · show (HhB S sB)ᴴ = HhB S sB
      unfold HhB; simp only [conjTranspose_add, Bc_herm H]
    · exact hrBH
    · exact hsBH
    · show (sBp S sB * rB S sB)ᴴ = sBp S sB * rB S sB
      rw [conjTranspose_mul, hrBH, hsBH, hab]
  · show HhB S sB = ∑ i : Fin 4, Bc S sB 0 i.castSucc
    simp only [Fin.sum_univ_four, cs0, cs1, cs2, cs3, HhB]
  · rw [hτe]; exact klein _ _ _ hHH hHa haH hHb hbH ha2 hb2 hab
  · intro i j
    have h1 := agr_mul (agrP H j.castSucc) (agr_tau H i)
    have h2 := agr_mul (agr_tau H i) (agrP H (xr j i).castSucc)
    apply bob_eq H h1 h2 _ (by rw [Matrix.mul_assoc, Bc_right H]) (by rw [Matrix.mul_assoc, tauB_right H])
    have := FA.hτP i (xr j i)
    rw [this, xr_assoc, xr_self, xr_zero]
  · intro i
    have h1 := agr_mul (agrP H 4) (agr_tau H i)
    have := FA.P4τ i
    rw [this] at h1
    exact (eqB_of_agr H h1 agr_zero (by rw [Matrix.mul_assoc, Bc_right H]) (by simp)).trans rfl

end BobFrame

/-! ## The state (C.3) -/

section StateForm

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}

theorem kron_absorb {k k' : ℕ} (X : Matrix (Fin k) S.Alice ℂ) (Y : Matrix (Fin k') S.Bob ℂ)
    (P : Matrix S.Alice S.Alice ℂ) (Q : Matrix S.Bob S.Bob ℂ) (hX : X * P = X) (hY : Y * Q = Y) :
    ((X ⊗ₖ Y) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω =
      ((X ⊗ₖ Y) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ ((jointOp P Q : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω) := by
  rw [mulVec_mulVec]; unfold jointOp; rw [kron3_mul, hX, hY]

theorem joint_PQ (H : Setup S Ω sA sB) (i j : Fin 5) :
    (jointOp (PP S sA i) (Bc S sB 0 j) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω =
      (aliceOp (PP S sA i * PP S sA j) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω := by
  rw [← aliceOp_bobOp, ← mulVec_mulVec, ← agrP H j, mulVec_mulVec, ← aliceOp_mul]

theorem joint_off (H : Setup S Ω sA sB) (i j : Fin 5) (hij : i ≠ j) :
    (jointOp (PP S sA i) (Bc S sB 0 j) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω = 0 := by
  rw [joint_PQ H, PP_mul H, if_neg hij]; simp [aliceOp]

variable {k l k' l' : ℕ} (V0 : Matrix S.Alice (Fin k) ℂ) (V4 : Matrix S.Alice (Fin l) ℂ)
  (W0 : Matrix S.Bob (Fin k') ℂ) (W4 : Matrix S.Bob (Fin l') ℂ)

theorem rowP (F : Frame (fun i : Fin 4 => PP S sA i.castSucc) (PP S sA 4) (tauA S sA) sA)
    (hV0 : V0 * V0ᴴ = PP S sA 0) (hV0' : V0ᴴ * V0 = 1) (i : Fin 4) :
    V0ᴴ * tauA S sA i * PP S sA i.castSucc = V0ᴴ * tauA S sA i := by
  have h := F.hτP i i
  simp only [xr_self] at h
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  have hVP : V0ᴴ * PP S sA 0 = V0ᴴ := by rw [← hV0, ← Matrix.mul_assoc, hV0', Matrix.one_mul]
  show V0ᴴ * PP S sA 0 * tauA S sA i = _
  rw [hVP]

theorem rowQ (F : Frame (fun i : Fin 4 => Bc S sB 0 i.castSucc) (Bc S sB 0 4) (tauB S sB) sB)
    (hW0 : W0 * W0ᴴ = Bc S sB 0 0) (hW0' : W0ᴴ * W0 = 1) (i : Fin 4) :
    W0ᴴ * tauB S sB i * Bc S sB 0 i.castSucc = W0ᴴ * tauB S sB i := by
  have h := F.hτP i i
  simp only [xr_self] at h
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  have hWQ : W0ᴴ * Bc S sB 0 0 = W0ᴴ := by rw [← hW0, ← Matrix.mul_assoc, hW0', Matrix.one_mul]
  show W0ᴴ * Bc S sB 0 0 * tauB S sB i = _
  rw [hWQ]

end StateForm

section StateForm2

variable {S : SelfTestG5.QPR.Strategy G5} {ιE : Type} [Fintype ιE] [DecidableEq ιE]
  {Ω : (S.Alice × S.Bob) × ιE → ℂ} {sA : Matrix S.Alice S.Alice ℂ} {sB : Matrix S.Bob S.Bob ℂ}
  {k l k' l' : ℕ} (V0 : Matrix S.Alice (Fin k) ℂ) (V4 : Matrix S.Alice (Fin l) ℂ)
  (W0 : Matrix S.Bob (Fin k') ℂ) (W4 : Matrix S.Bob (Fin l') ℂ)

theorem diag_form (H : Setup S Ω sA sB) (hV0 : V0 * V0ᴴ = PP S sA 0) (hV0' : V0ᴴ * V0 = 1)
    (hW0 : W0 * W0ᴴ = Bc S sB 0 0) (hW0' : W0ᴴ * W0 = 1) (i : Fin 4) :
    (((V0ᴴ * tauA S sA i) ⊗ₖ (W0ᴴ * tauB S sB i)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω =
      ((V0ᴴ ⊗ₖ W0ᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ
        ((aliceOp (PP S sA 0 * tauA S sA 0 * PP S sA 0) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω) := by
  have FA := frameA H
  have hVP : V0ᴴ * PP S sA 0 = V0ᴴ := by rw [← hV0, ← Matrix.mul_assoc, hV0', Matrix.one_mul]
  have hWQ : W0ᴴ * Bc S sB 0 0 = W0ᴴ := by rw [← hW0, ← Matrix.mul_assoc, hW0', Matrix.one_mul]
  have e1 : (((V0ᴴ * tauA S sA i) ⊗ₖ (W0ᴴ * tauB S sB i)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) =
      ((V0ᴴ ⊗ₖ W0ᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *
        (((PP S sA 0 * tauA S sA i) ⊗ₖ (Bc S sB 0 0 * tauB S sB i)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) := by
    rw [kron3_mul, ← Matrix.mul_assoc, hVP, ← Matrix.mul_assoc, hWQ]
  have hag : Agr Ω (tauA S sA i * PP S sA 0) (Bc S sB 0 0 * tauB S sB i) :=
    agr_mul (agr_tau H i) (agrP H 0)
  have hab := aliceOp_bobOp (ιA := S.Alice) (ιB := S.Bob) (ιE := ιE) (PP S sA 0 * tauA S sA i)
    (Bc S sB 0 0 * tauB S sB i)
  unfold jointOp at hab
  have hsq : PP S sA 0 * tauA S sA i * (tauA S sA i * PP S sA 0) = PP S sA 0 * tauA S sA 0 * PP S sA 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (tauA S sA i), FA.hττ, xr_self, ← Matrix.mul_assoc]
  have j1 : (((PP S sA 0 * tauA S sA i) ⊗ₖ (Bc S sB 0 0 * tauB S sB i)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω =
      (aliceOp (PP S sA 0 * tauA S sA 0 * PP S sA 0) : Matrix ((S.Alice × S.Bob) × ιE) _ ℂ) *ᵥ Ω := by
    rw [← hab, ← mulVec_mulVec, ← hag, mulVec_mulVec, ← aliceOp_mul, hsq]
  rw [e1, ← mulVec_mulVec, j1]

theorem Cf_inl {k l : ℕ} {n : Type} [Fintype n] (V0 : Matrix n (Fin k) ℂ) (V4 : Matrix n (Fin l) ℂ)
    (τ : Fin 4 → Matrix n n ℂ) (i : Fin 4) (κ : Fin k) (α : n) :
    Cf V0 V4 τ (Sum.inl (i, κ)) α = (V0ᴴ * τ i) κ α := by
  simp [Cf, R1, Matrix.fromRows_apply_inl]

theorem Cf_inr {k l : ℕ} {n : Type} [Fintype n] (V0 : Matrix n (Fin k) ℂ) (V4 : Matrix n (Fin l) ℂ)
    (τ : Fin 4 → Matrix n n ℂ) (l' : Fin l) (α : n) :
    Cf V0 V4 τ (Sum.inr l') α = V4ᴴ l' α := by
  simp [Cf, Matrix.fromRows_apply_inr]

theorem state_c3 (H : Setup S Ω sA sB) (hV0 : V0 * V0ᴴ = PP S sA 0) (hV0' : V0ᴴ * V0 = 1)
    (hV4 : V4 * V4ᴴ = PP S sA 4) (hV4' : V4ᴴ * V4 = 1)
    (hW0 : W0 * W0ᴴ = Bc S sB 0 0) (hW0' : W0ᴴ * W0 = 1)
    (hW4 : W4 * W4ᴴ = Bc S sB 0 4) (hW4' : W4ᴴ * W4 = 1) :
    ((Cf V0 V4 (tauA S sA) ⊗ₖ Cf W0 W4 (tauB S sB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω =
      c3vec (fun z : (Fin k × Fin k') × ιE =>
          (((Cf V0 V4 (tauA S sA) ⊗ₖ Cf W0 W4 (tauB S sB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω)
            ((Sum.inl (0, z.1.1), Sum.inl (0, z.1.2)), z.2))
        (fun z : (Fin l × Fin l') × ιE =>
          (((Cf V0 V4 (tauA S sA) ⊗ₖ Cf W0 W4 (tauB S sB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω)
            ((Sum.inr z.1.1, Sum.inr z.1.2), z.2)) := by
  have FA := frameA H
  have FB := frameB H
  have hV4P : V4ᴴ * PP S sA 4 = V4ᴴ := by rw [← hV4, ← Matrix.mul_assoc, hV4', Matrix.one_mul]
  have hW4Q : W4ᴴ * Bc S sB 0 4 = W4ᴴ := by rw [← hW4, ← Matrix.mul_assoc, hW4', Matrix.one_mul]
  -- entries of the identified vector
  have eII : ∀ (i j : Fin 4) (κ : Fin k) (κ' : Fin k') (e : ιE),
      (((Cf V0 V4 (tauA S sA) ⊗ₖ Cf W0 W4 (tauB S sB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω)
        ((Sum.inl (i, κ), Sum.inl (j, κ')), e) =
      ((((V0ᴴ * tauA S sA i) ⊗ₖ (W0ᴴ * tauB S sB j)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω) ((κ, κ'), e) := by
    intro i j κ κ' e; rw [kron3_apply, kron3_apply]; simp only [Cf_inl]
  have eIL : ∀ (i : Fin 4) (κ : Fin k) (l2 : Fin l') (e : ιE),
      (((Cf V0 V4 (tauA S sA) ⊗ₖ Cf W0 W4 (tauB S sB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω)
        ((Sum.inl (i, κ), Sum.inr l2), e) =
      ((((V0ᴴ * tauA S sA i) ⊗ₖ W4ᴴ) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω) ((κ, l2), e) := by
    intro i κ l2 e; rw [kron3_apply, kron3_apply]; simp only [Cf_inl, Cf_inr]
  have eLI : ∀ (l1 : Fin l) (j : Fin 4) (κ' : Fin k') (e : ιE),
      (((Cf V0 V4 (tauA S sA) ⊗ₖ Cf W0 W4 (tauB S sB)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω)
        ((Sum.inr l1, Sum.inl (j, κ')), e) =
      (((V4ᴴ ⊗ₖ (W0ᴴ * tauB S sB j)) ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω) ((l1, κ'), e) := by
    intro l1 j κ' e; rw [kron3_apply, kron3_apply]; simp only [Cf_inl, Cf_inr]
  have cs_ne4 : ∀ i : Fin 4, (i.castSucc : Fin 5) ≠ 4 := by intro i; fin_cases i <;> decide
  funext ⟨⟨p, q⟩, e⟩
  rcases p with ⟨i, κ⟩ | l1 <;> rcases q with ⟨j, κ'⟩ | l2
  · simp only [c3vec]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      rw [eII, eII, diag_form V0 W0 H hV0 hV0' hW0 hW0' i, diag_form V0 W0 H hV0 hV0' hW0 hW0' 0]
    · simp only [hij, if_false]
      rw [eII, kron_absorb _ _ (PP S sA i.castSucc) (Bc S sB 0 j.castSucc) (rowP V0 FA hV0 hV0' i)
        (rowQ W0 FB hW0 hW0' j), joint_off H _ _ (by simpa [Fin.castSucc_inj] using hij)]
      simp
  · simp only [c3vec]
    rw [eIL, kron_absorb _ _ (PP S sA i.castSucc) (Bc S sB 0 4) (rowP V0 FA hV0 hV0' i) hW4Q,
      joint_off H _ _ (cs_ne4 i)]
    simp
  · simp only [c3vec]
    rw [eLI, kron_absorb _ _ (PP S sA 4) (Bc S sB 0 j.castSucc) hV4P (rowQ W0 FB hW0 hW0' j),
      joint_off H _ _ (Ne.symm (cs_ne4 j))]
    simp
  · simp only [c3vec]

end StateForm2

theorem projP_eq {S : SelfTestG5.QPR.Strategy G5} (sA : Matrix S.Alice S.Alice ℂ) (i : Fin 5) :
    projP (Ac S sA) i = PP S sA i := by
  fin_cases i <;> simp [projP, opU, opV, opW, opT, PP, AS_pair]

end W59D


open SelfTestG5 W59D

/-- **Lemma C.1** (arXiv:2609.24349v1, pp. 24–25). -/
theorem solution (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1)
    {ιE : Type} [Fintype ιE] [DecidableEq ιE] (Ω : (S.Alice × S.Bob) × ιE → ℂ)
    (hΩ : IsPurification S.state.matrix Ω) (sA : Matrix S.Alice S.Alice ℂ)
    (sB : Matrix S.Bob S.Bob ℂ) (hsA : IsSupportProj sA (reducedA S.state.matrix))
    (hsB : IsSupportProj sB (reducedB S.state.matrix)) :
    ∃ (kA lA kB lB : ℕ) (CA : Matrix ((Fin 4 × Fin kA) ⊕ Fin lA) S.Alice ℂ)
      (CB : Matrix ((Fin 4 × Fin kB) ⊕ Fin lB) S.Bob ℂ)
      (η : (Fin kA × Fin kB) × ιE → ℂ) (ϕ : (Fin lA × Fin lB) × ιE → ℂ),
      IsC1Identification (fun x a => sA * (S.aliceMeasurement x).effect a * sA)
        (fun y b => sB * (S.bobMeasurement y).effect b * sB) sA sB Ω CA CB η ϕ := by
  have hΩρ : WildeQIT.partialTraceRight (vecMulVec Ω (star Ω)) = S.state.matrix := hΩ
  have H : Setup S Ω sA sB := ⟨hS, hΩ, by rw [hΩρ]; exact hsA, by rw [hΩρ]; exact hsB⟩
  have FA := frameA H
  have FB := frameB H
  have hP00 : PP S sA 0 * PP S sA 0 = PP S sA 0 := by have := PP_mul H 0 0; simpa using this
  have hQ00 : Bc S sB 0 0 * Bc S sB 0 0 = Bc S sB 0 0 := by have := pvmQ H 0 0; simpa using this
  have hQ44 : Bc S sB 0 4 * Bc S sB 0 4 = Bc S sB 0 4 := by have := pvmQ H 4 4; simpa using this
  obtain ⟨k, V0, hV0', hV0⟩ := exists_basis (PP S sA 0) (PP_herm H 0) hP00
  obtain ⟨l, V4, hV4', hV4⟩ := exists_basis (PP S sA 4) (PP_herm H 4) (PP44 H)
  obtain ⟨k', W0, hW0', hW0⟩ := exists_basis (Bc S sB 0 0) (Bc_herm H 0 0) hQ00
  obtain ⟨l', W4, hW4', hW4⟩ := exists_basis (Bc S sB 0 4) (Bc_herm H 0 4) hQ44
  have hV0c : V0 * V0ᴴ = (fun i : Fin 4 => PP S sA i.castSucc) 0 := by
    show V0 * V0ᴴ = PP S sA (Fin.castSucc 0); rw [cs0]; exact hV0
  have hW0c : W0 * W0ᴴ = (fun i : Fin 4 => Bc S sB 0 i.castSucc) 0 := by
    show W0 * W0ᴴ = Bc S sB 0 (Fin.castSucc 0); rw [cs0]; exact hW0
  refine ⟨k, l, k', l', Cf V0 V4 (tauA S sA), Cf W0 W4 (tauB S sB), _, _,
    Cf_one V0 V4 FA hV0c hV0' hV4 hV4', Cf_s V0 V4 FA hV0c hV0' hV4 hV4',
    Cf_one W0 W4 FB hW0c hW0' hW4 hW4', Cf_s W0 W4 FB hW0c hW0' hW4 hW4', ?_, ?_,
    state_c3 V0 V4 W0 W4 H hV0 hV0' hV4 hV4' hW0 hW0' hW4 hW4', ?_⟩
  · intro i
    show Cf V0 V4 (tauA S sA) * projP (Ac S sA) i * (Cf V0 V4 (tauA S sA))ᴴ = coordProj i
    rw [projP_eq]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact phi_P V0 V4 FA hV0c hV0' hV4 hV4' 0
    · exact phi_P V0 V4 FA hV0c hV0' hV4 hV4' 1
    · exact phi_P V0 V4 FA hV0c hV0' hV4 hV4' 2
    · exact phi_P V0 V4 FA hV0c hV0' hV4 hV4' 3
    · exact phi_P4 V0 V4 FA hV0c hV0' hV4 hV4'
  · intro i
    show Cf W0 W4 (tauB S sB) * Bc S sB 0 i * (Cf W0 W4 (tauB S sB))ᴴ = coordProj i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact phi_P W0 W4 FB hW0c hW0' hW4 hW4' 0
    · exact phi_P W0 W4 FB hW0c hW0' hW4 hW4' 1
    · exact phi_P W0 W4 FB hW0c hW0' hW4 hW4' 2
    · exact phi_P W0 W4 FB hW0c hW0' hW4 hW4' 3
    · exact phi_P4 W0 W4 FB hW0c hW0' hW4 hW4'
  · intro x a hxa
    exact knownA H V0 V4 hV0 hV0' hV4 hV4' x a hxa
