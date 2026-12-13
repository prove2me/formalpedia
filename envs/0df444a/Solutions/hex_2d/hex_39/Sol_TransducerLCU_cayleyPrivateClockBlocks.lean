-- Prove2me | solution 1 for TransducerLCU.cayleyPrivateClockBlocks
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T14:43:32.916853+00:00
-- url     : https://prove2.me/submissions/b8689863-c101-4115-8105-23ec219b62f6

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

import Theorems.hex_59.hex_12.Thm_TransducerLCU_cayleySelectSandwich
import Theorems.hex_87.hex_a8.Thm_TransducerLCU_selectedClockCatalystGraph

open Matrix TransducerLCU

noncomputable section
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

attribute [default_instance 200] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem clockGramBound {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (M : Matrix B A ℂ) (b : ℝ) (hb : 0 ≤ b) (h : ‖Mᴴ * M‖ ≤ b ^ 2) :
    ‖M‖ ≤ b := by
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith [norm_nonneg M]

private theorem clockNormOne {A : Type} [Fintype A] [DecidableEq A] :
    ‖(1 : Matrix A A ℂ)‖ ≤ 1 := by
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, one_mul] at hh
  nlinarith [sq_nonneg (‖(1 : Matrix A A ℂ)‖ - 1)]

private theorem clockNormUnitary {A : Type} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ) : ‖U‖ ≤ 1 := by
  apply clockGramBound U 1 (by norm_num)
  have h : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [h, one_pow]
  exact clockNormOne

private theorem clockEmbedding {A C : Type} [Fintype A] [DecidableEq A]
    [Fintype C] [DecidableEq C] (f : A → C) (hf : Function.Injective f) :
    let J := (1 : Matrix C C ℂ).submatrix id f
    ‖J‖ ≤ 1 := by
  dsimp only
  apply clockGramBound _ 1 (by norm_num)
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  have he := Matrix.one_submatrix_mul f (Equiv.refl C) ((1 : Matrix C C ℂ).submatrix id f)
  change (1 : Matrix C C ℂ).submatrix f id * (1 : Matrix C C ℂ).submatrix id f =
    (1 : Matrix C C ℂ).submatrix f f at he
  rw [he, Matrix.submatrix_one f hf, one_pow]
  exact clockNormOne

private theorem clockNilpotentResolvent {B : Type} [Fintype B] [DecidableEq B]
    (T : Matrix B B ℂ) (g : B → ℕ) (n : ℕ) (hg : ∀ b, g b < n)
    (hStep : ∀ i j, g i ≠ g j + 1 → T i j = 0)
    (hNorm : ‖T‖ ≤ 1) : IsUnit (1 - T) ∧ ‖(1 - T)⁻¹‖ ≤ n := by
  have hPow (k : ℕ) (i j : B) : g i ≠ g j + k → (T ^ k) i j = 0 := by
    induction k generalizing i j with
    | zero =>
      intro hij
      simp only [Nat.add_zero] at hij
      rw [pow_zero, Matrix.one_apply_ne]
      exact fun he => hij (congrArg g he)
    | succ k ih =>
      intro hij
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro b _
      by_cases h : g b = g j + 1
      · rw [ih i b (by omega), zero_mul]
      · rw [hStep b j h, mul_zero]
  have hNil : T ^ n = 0 := by
    ext i j
    exact hPow n i j (by have hi := hg i; omega)
  let W := ∑ k ∈ Finset.range n, T ^ k
  have hInv : (1 - T) * W = 1 := by
    simpa [W, hNil] using mul_neg_geom_sum T n
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hInv), ?_⟩
  rw [Matrix.inv_eq_right_inv hInv]
  calc
    ‖W‖ ≤ ∑ k ∈ Finset.range n, ‖T ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      cases k with
      | zero => simpa only [pow_zero] using (clockNormOne (A := B))
      | succ k =>
        exact (norm_pow_le' T (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg _) hNorm)
    _ = _ := by simp

private theorem clockSubmatrixNorm {A B C D : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (M : Matrix C D ℂ) (f : A → C) (g : B → D)
    (hf : Function.Injective f) (hg : Function.Injective g) : ‖M.submatrix f g‖ ≤ ‖M‖ := by
  let J := (1 : Matrix C C ℂ).submatrix id f
  let K := (1 : Matrix D D ℂ).submatrix id g
  have hJ : ‖Jᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact clockEmbedding f hf
  have hK : ‖K‖ ≤ 1 := clockEmbedding g hg
  have hComp : Jᴴ * M * K = M.submatrix f g := by
    dsimp only [J, K]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    have he := Matrix.one_submatrix_mul f (Equiv.refl C) M
    change (1 : Matrix C C ℂ).submatrix f id * M = M.submatrix f id at he
    rw [he]
    exact Matrix.mul_submatrix_one (Equiv.refl D) g (M.submatrix f id)
  rw [← hComp]
  calc
    _ ≤ ‖Jᴴ * M‖ * ‖K‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖M‖ * 1 := by
      refine mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans ?_) hK (norm_nonneg _) (norm_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ (norm_nonneg M)
    _ = _ := mul_one _

private theorem clockPhaseDiagonal {Sys Sig Ix : Type}
    [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) :
    (Complex.I • (1 - (2 : ℂ) • (Matrix.of fun a b : Ix × (Sig × Sys) =>
      if a = b ∧ a.1 = i0 ∧ a.2.1 = sig0 then (1 : ℂ) else 0))) =
      Matrix.diagonal (fun a => if a.1 = i0 ∧ a.2.1 = sig0 then -Complex.I else Complex.I) := by
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases hp : a.1 = i0 ∧ a.2.1 = sig0
    · simp [hp]; ring
    · simp [hp]
  · simp [hab]

private def ixBlocks {Ix H : Type} [DecidableEq Ix] (M : Ix → Matrix H H ℂ) :
    Matrix (Ix × H) (Ix × H) ℂ :=
  (Matrix.blockDiagonal M).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

private theorem ixBlocks_entry {Ix H : Type} [DecidableEq Ix] (M : Ix → Matrix H H ℂ)
    (x y : Ix × H) : ixBlocks M x y = if x.1 = y.1 then M x.1 x.2 y.2 else 0 := rfl

private theorem ixBlocks_mul {Ix H : Type} [Fintype Ix] [Fintype H] [DecidableEq Ix]
    (M N : Ix → Matrix H H ℂ) :
    ixBlocks M * ixBlocks N = ixBlocks (fun j => M j * N j) := by
  unfold ixBlocks
  rw [Matrix.submatrix_mul_equiv, Matrix.blockDiagonal_mul]

private theorem ixBlocks_star {Ix H : Type} [DecidableEq Ix] (M : Ix → Matrix H H ℂ) :
    (ixBlocks M)ᴴ = ixBlocks (fun j => (M j)ᴴ) := by
  unfold ixBlocks
  rw [Matrix.conjTranspose_submatrix, Matrix.blockDiagonal_conjTranspose]

private theorem ixBlocks_one {Ix H : Type} [DecidableEq Ix] [DecidableEq H] :
    ixBlocks (fun _ : Ix => (1 : Matrix H H ℂ)) = 1 := by
  unfold ixBlocks
  change (Matrix.blockDiagonal (1 : Ix → Matrix H H ℂ)).submatrix _ _ = _
  rw [Matrix.blockDiagonal_one, Matrix.submatrix_one_equiv]

private theorem selectUnitary {Ix H : Type} [Fintype Ix] [DecidableEq Ix] [Fintype H] [DecidableEq H]
    {r : ℕ} (D : SharedCircuits H Ix r) (P : Fin r → Matrix H H ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup H ℂ) : D.selQ P ∈ Matrix.unitaryGroup _ ℂ := by
  have hQ (j : D.SelIdx) : D.Q P j.1 j.2 ∈ Matrix.unitaryGroup H ℂ := by
    unfold SharedCircuits.Q
    split_ifs
    · apply Matrix.mem_unitaryGroup_iff.mpr
      change (P (D.label j.1 j.2).1)ᴴ * ((P (D.label j.1 j.2).1)ᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (hP _)
    · exact hP _
  apply Matrix.mem_unitaryGroup_iff.mpr
  change ixBlocks (fun j : D.SelIdx => D.Q P j.1 j.2) *
    (ixBlocks (fun j : D.SelIdx => D.Q P j.1 j.2))ᴴ = 1
  rw [ixBlocks_star, ixBlocks_mul]
  have h : (fun j : D.SelIdx => D.Q P j.1 j.2 * (D.Q P j.1 j.2)ᴴ) = fun _ => 1 :=
    funext fun j => Matrix.mem_unitaryGroup_iff.mp (hQ j)
  rw [h, ixBlocks_one]

private theorem diagonalPathsUnitary {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (U : Matrix B B ℂ)
    (hU : U ∈ Matrix.unitaryGroup B ℂ) :
    Matrix.fromBlocks (1 : Matrix A A ℂ) 0 0 U ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change Matrix.fromBlocks (1 : Matrix A A ℂ) 0 0 U *
    (Matrix.fromBlocks (1 : Matrix A A ℂ) 0 0 U)ᴴ = 1
  have hh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hh, Matrix.fromBlocks_one]

private theorem unitaryFromBlocks {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix A A ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ) :
    Matrix.fromBlocks U 0 0 (1 : Matrix B B ℂ) ∈ Matrix.unitaryGroup (A ⊕ B) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change Matrix.fromBlocks U 0 0 (1 : Matrix B B ℂ) *
    (Matrix.fromBlocks U 0 0 (1 : Matrix B B ℂ))ᴴ = 1
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, h, Matrix.fromBlocks_one]

private theorem unitaryKronOne {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix A A ℂ) (hU : U ∈ Matrix.unitaryGroup A ℂ) :
    (U ⊗ₖ (1 : Matrix B B ℂ)) ∈ Matrix.unitaryGroup (A × B) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change (U ⊗ₖ (1 : Matrix B B ℂ)) * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ = 1
  have h : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, h, mul_one, Matrix.one_kronecker_one]

private theorem clockSelectUnitary {Sys Sig Ix : Type}
    [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] {r : ℕ} (D : SharedCircuits (Sig × Sys) Ix r)
    (i0 : Ix) (sig0 : Sig) (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup _ ℂ) :
    selectTransducer D P ∈ Matrix.unitaryGroup _ ℂ := by
  obtain ⟨W₀, W₁, hW₀, hW₁, hSand⟩ := cayleySelectSandwich i0 sig0 D 1 (one_mem _)
  let d : Ix × (Sig × Sys) → ℂ :=
    fun a => if a.1 = i0 ∧ a.2.1 = sig0 then -Complex.I else Complex.I
  have hd : (Matrix.diagonal d) ∈ Matrix.unitaryGroup (Ix × (Sig × Sys)) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    by_cases hp : a.1 = i0 ∧ a.2.1 = sig0 <;> simp [d, hp, Complex.I_mul_I]
  have hPhi : phaseOp D i0 sig0 ∈ Matrix.unitaryGroup _ ℂ := by
    unfold phaseOp
    rw [clockPhaseDiagonal]
    exact unitaryFromBlocks _ hd
  have hBig : bigUp D (1 : Matrix Ix Ix ℂ) = 1 := by
    change Matrix.fromBlocks ((1 : Matrix Ix Ix ℂ) ⊗ₖ (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)) 0 0 1 = _
    rw [Matrix.one_kronecker_one, Matrix.fromBlocks_one]
  have hMain : cayleyS D i0 sig0 1 P ∈ Matrix.unitaryGroup _ ℂ := by
    rw [hSand]
    exact (Matrix.unitaryGroup _ ℂ).mul_mem
      ((Matrix.unitaryGroup _ ℂ).mul_mem hW₁ (diagonalPathsUnitary _ (selectUnitary D P hP))) hW₀
  have heq : (phaseOp D i0 sig0)ᴴ * cayleyS D i0 sig0 1 P = selectTransducer D P := by
    have hLeft : (phaseOp D i0 sig0)ᴴ * phaseOp D i0 sig0 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hPhi
    simp [cayleyS, hBig, ← Matrix.mul_assoc, hLeft]
  rw [← heq]
  apply (Matrix.unitaryGroup _ ℂ).mul_mem _ hMain
  apply Matrix.mem_unitaryGroup_iff.mpr
  change (phaseOp D i0 sig0)ᴴ * ((phaseOp D i0 sig0)ᴴ)ᴴ = 1
  rw [Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hPhi

private theorem clockSubmatrixProd {A B C I J : Type} [Fintype B]
    (M : Matrix A B ℂ) (N : Matrix B C ℂ) (f : I → A) (g : J → C) :
    (M * N).submatrix f g = M.submatrix f id * N.submatrix id g := rfl

set_option maxHeartbeats 1500000 in
theorem solution
    {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (hC : 1 ≤ D.Cmax)
    (Up : Matrix Ix Ix ℂ) (hUp : Up ∈ Matrix.unitaryGroup _ ℂ)
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ)
    (hP : ∀ i, P i ∈ Matrix.unitaryGroup _ ℂ)
    (hHerm : ∀ j, (D.U P j)ᴴ = D.U P j) :
    let A := CayRest (Sys := Sys) i0 sig0
    let B := D.SelIdx × (Sig × Sys)
    ∃ (H : Matrix A A ℂ) (E : Matrix A B ℂ) (F : Matrix B A ℂ) (T : Matrix B B ℂ),
      tBlock (cayleySplit D i0 sig0 Up P) = Matrix.fromBlocks (Complex.I • H) (Complex.I • E) F T ∧
      IsUnit (1 - T) ∧ ‖(1 - T)⁻¹‖ ≤ D.Cmax ∧
      ‖E * (1 - T)⁻¹‖ ≤ Real.sqrt D.Cmax ∧
      ‖(1 - T)⁻¹ * F‖ ≤ Real.sqrt D.Cmax ∧
      (H + E * (1 - T)⁻¹ * F).IsHermitian := by
  dsimp only
  let A := Ix × (Sig × Sys)
  let B := D.SelIdx × (Sig × Sys)
  let C := CayRest (Sys := Sys) i0 sig0
  letI : DecidableEq C :=
    inferInstanceAs (DecidableEq {x : Ix × (Sig × Sys) // ¬ (x.1 = i0 ∧ x.2.1 = sig0)})
  let S := selectTransducer D P
  let A₀ := S.toBlocks₁₁
  let E₀ := S.toBlocks₁₂
  let F₀ := S.toBlocks₂₁
  let T := S.toBlocks₂₂
  let R := (1 - T)⁻¹
  let U : Matrix A A ℂ := Up ⊗ₖ (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)
  let J : C → A := Subtype.val
  let H := (Uᴴ * A₀ * U).submatrix J J
  let E := (Uᴴ * E₀).submatrix J id
  let F := (F₀ * U).submatrix id J
  have hBlock : Matrix.fromBlocks A₀ E₀ F₀ T = S := Matrix.fromBlocks_toBlocks _
  have hS : S ∈ Matrix.unitaryGroup _ ℂ := clockSelectUnitary D i0 sig0 P hP
  have hUnorm : ‖U‖ ≤ 1 := clockNormUnitary _ (unitaryKronOne Up hUp)
  have hTnorm : ‖T‖ ≤ 1 := (clockSubmatrixNorm S Sum.inr Sum.inr Sum.inr_injective Sum.inr_injective).trans
    (clockNormUnitary _ hS)
  let g : B → ℕ := fun x => x.1.2.val
  have hGrade (x : B) : g x < D.Cmax :=
    x.1.2.isLt.trans_le (Finset.le_sup (f := D.C) (Finset.mem_univ x.1.1))
  have hStep (x y : B) (h : g x ≠ g y + 1) : T x y = 0 := by
    change (if hj : x.1.1 = y.1.1 then
      clockT (D.G y.1.1) (D.Q P y.1.1) (Fin.cast (congrArg D.C hj) x.1.2, x.2) (y.1.2, y.2)
      else 0) = 0
    split
    · simp [clockT, g, h]
    · rfl
  obtain ⟨hInv, hR⟩ := clockNilpotentResolvent T g D.Cmax hGrade hStep hTnorm
  have hRT : R * (1 - T) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (1 - T)).mp hInv)
  have hTR : (1 - T) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (1 - T)).mp hInv)
  let M : Matrix A A ℂ := fun x y => if x.1 = y.1 then D.U P x.1 x.2 y.2 else 0
  obtain ⟨Γ, hGraph, hGram⟩ := selectedClockCatalystGraph D P hP
  change S * Matrix.fromRows (1 : Matrix A A ℂ) Γ = Matrix.fromRows M Γ at hGraph
  change Γᴴ * Γ = Matrix.diagonal (fun x : A => (D.C x.1 : ℂ)) at hGram
  have hSS : Sᴴ * S = 1 := Matrix.mem_unitaryGroup_iff'.mp hS
  have hGraph' : Sᴴ * Matrix.fromRows M Γ = Matrix.fromRows (1 : Matrix A A ℂ) Γ := by
    rw [← hGraph, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
  have hRows : A₀ + E₀ * Γ = M ∧ F₀ + T * Γ = Γ := by
    rw [← hBlock, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one] at hGraph
    exact ⟨congrArg (fun X => X.submatrix Sum.inl id) hGraph,
      congrArg (fun X => X.submatrix Sum.inr id) hGraph⟩
  have hRow' : E₀ᴴ * M + Tᴴ * Γ = Γ := by
    rw [← hBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_mul_fromRows] at hGraph'
    exact congrArg (fun X => X.submatrix Sum.inr id) hGraph'
  have hRF : R * F₀ = Γ := by
    have hh : (1 - T) * Γ = F₀ := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      exact sub_eq_of_eq_add (by simpa only [add_comm] using hRows.2.symm)
    rw [← hh, ← Matrix.mul_assoc, hRT, Matrix.one_mul]
  have hMU : M ∈ Matrix.unitaryGroup _ ℂ := by
    let X := Matrix.fromRows (1 : Matrix A A ℂ) Γ
    let Y := Matrix.fromRows M Γ
    have hh : Xᴴ * X = Yᴴ * Y := by
      change S * X = Y at hGraph
      rw [← hGraph, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Sᴴ, hSS, Matrix.one_mul]
    dsimp only [X, Y] at hh
    simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_one, Matrix.one_mul] at hh
    exact Matrix.mem_unitaryGroup_iff'.mpr (add_right_cancel hh.symm)
  have hER : E₀ * R = M * Γᴴ := by
    have hh := congrArg Matrix.conjTranspose hRow'
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at hh
    have ht : Mᴴ * E₀ = Γᴴ * (1 - T) := by
      rw [Matrix.mul_sub, Matrix.mul_one, eq_sub_iff_add_eq]
      exact hh
    have hMM : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hMU
    calc
      _ = M * (Mᴴ * E₀ * R) := by rw [← Matrix.mul_assoc M, ← Matrix.mul_assoc M, hMM, Matrix.one_mul]
      _ = _ := by rw [ht, Matrix.mul_assoc Γᴴ, hTR, Matrix.mul_one]
  have hΓ : ‖Γ‖ ≤ Real.sqrt D.Cmax := by
    apply clockGramBound Γ _ (Real.sqrt_nonneg _)
    rw [hGram, Real.sq_sqrt (by positivity), Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro x
    rw [Complex.norm_natCast]
    exact_mod_cast (Finset.le_sup (f := D.C) (Finset.mem_univ x.1))
  have hER' : E * R = (Uᴴ * (M * Γᴴ)).submatrix J id := by
    rw [← hER, ← Matrix.mul_assoc, clockSubmatrixProd]
    rfl
  have hRF' : R * F = (Γ * U).submatrix id J := by
    rw [← hRF, Matrix.mul_assoc, clockSubmatrixProd]
    rfl
  have hEn : ‖E * R‖ ≤ Real.sqrt D.Cmax := by
    rw [hER']
    refine (clockSubmatrixNorm _ J id Subtype.val_injective Function.injective_id).trans ?_
    have hMn := clockNormUnitary M hMU
    have hAdj : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUnorm
    have hΓ' : ‖Γᴴ‖ ≤ Real.sqrt D.Cmax := by rw [Matrix.l2_opNorm_conjTranspose]; exact hΓ
    calc
      _ ≤ ‖Uᴴ‖ * ‖M * Γᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * (1 * Real.sqrt D.Cmax) := by
        exact mul_le_mul hAdj ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul hMn hΓ' (norm_nonneg _) zero_le_one)) (norm_nonneg _) zero_le_one
      _ = _ := by simp
  have hFn : ‖R * F‖ ≤ Real.sqrt D.Cmax := by
    rw [hRF']
    refine (clockSubmatrixNorm _ id J Function.injective_id Subtype.val_injective).trans ?_
    simpa only [mul_one] using (Matrix.l2_opNorm_mul Γ U).trans
      (mul_le_mul hΓ hUnorm (norm_nonneg _) (Real.sqrt_nonneg _))
  have hMH : M.IsHermitian := by
    ext x y
    change star (if y.1 = x.1 then D.U P y.1 y.2 x.2 else 0) =
      (if x.1 = y.1 then D.U P x.1 x.2 y.2 else 0)
    by_cases h : x.1 = y.1
    · simp only [h, if_true]
      exact congrFun (congrFun (hHerm y.1) x.2) y.2
    · simp [h, Ne.symm h]
  have hEff : H + E * R * F = (Uᴴ * M * U).submatrix J J := by
    have hRowM : A₀ + E₀ * Γ = M := hRows.1
    calc
      _ = (Uᴴ * A₀ * U).submatrix J J +
          (Uᴴ * (E₀ * Γ) * U).submatrix J J := by
        rw [Matrix.mul_assoc E R F, hRF']
        dsimp only [H, E]
        rw [← clockSubmatrixProd]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        change (Uᴴ * A₀ * U + Uᴴ * (E₀ * Γ) * U).submatrix J J = _
        rw [← Matrix.add_mul, ← Matrix.mul_add, hRowM]
  have hZ : (H + E * R * F).IsHermitian := by
    rw [hEff]
    exact (Matrix.isHermitian_conjTranspose_mul_mul U hMH).submatrix J
  let φ : Matrix A A ℂ :=
    Matrix.diagonal (fun a : A => if a.1 = i0 ∧ a.2.1 = sig0 then -Complex.I else Complex.I)
  have hPhi : phaseOp D i0 sig0 = Matrix.fromBlocks φ 0 0 (1 : Matrix B B ℂ) := by
    unfold phaseOp
    congr 1
    exact clockPhaseDiagonal i0 sig0
  have hRaw : cayleyS D i0 sig0 Up P =
      Matrix.fromBlocks (φ * (Uᴴ * A₀ * U)) (φ * (Uᴴ * E₀)) (F₀ * U) T := by
    unfold cayleyS
    rw [hPhi]
    change Matrix.fromBlocks φ 0 0 1 * (Matrix.fromBlocks U 0 0 (1 : Matrix B B ℂ))ᴴ *
      S * Matrix.fromBlocks U 0 0 1 = _
    rw [← hBlock]
    simp only [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_assoc,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one]
  have hPrivate : tBlock (cayleySplit D i0 sig0 Up P) =
      Matrix.fromBlocks (Complex.I • H) (Complex.I • E) F T := by
    ext (a | b) (a' | b')
    · change cayleyS D i0 sig0 Up P (Sum.inl a.val) (Sum.inl a'.val) = _
      rw [hRaw]
      change (φ * (Uᴴ * A₀ * U)) a.val a'.val = Complex.I * H a a'
      rw [show φ = Matrix.diagonal _ by rfl, Matrix.diagonal_mul]
      simp [a.property, H, J]
    · change cayleyS D i0 sig0 Up P (Sum.inl a.val) (Sum.inr b') = _
      rw [hRaw]
      change (φ * (Uᴴ * E₀)) a.val b' = Complex.I * E a b'
      rw [show φ = Matrix.diagonal _ by rfl, Matrix.diagonal_mul]
      simp [a.property, E, J]
    · change cayleyS D i0 sig0 Up P (Sum.inr b) (Sum.inl a'.val) = _
      rw [hRaw]
      rfl
    · change cayleyS D i0 sig0 Up P (Sum.inr b) (Sum.inr b') = _
      rw [hRaw]
      rfl
  exact ⟨H, E, F, T, hPrivate, hInv, hR, hEn, hFn, hZ⟩
