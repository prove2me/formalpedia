-- Prove2me | solution 1 for QSampVerif.lemma_12_14
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T17:14:45.473819+00:00
-- url     : https://prove2.me/submissions/9ac1699d-18be-40e9-9ea9-371bdec3e8c2

import Definitions.hex_a4.hex_7b.Def_QSampVerif_physTest

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QSampVerif

private noncomputable def phaseAverage {m n : Type*} (A B : Matrix m n ℂ) (k : Fin 4) :
    Matrix m n ℂ :=
  (2⁻¹ : ℂ) • (A + zPhase k • B)

private lemma phase_norm (k : Fin 4) : ‖zPhase k‖ = 1 := by
  simp [zPhase, norm_pow]

private lemma contraction_iff_norm_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) : (1 - Aᴴ * A).PosSemidef ↔ ‖A‖ ≤ 1 := by
  rw [← Matrix.le_iff,
    ← CStarAlgebra.norm_le_one_iff_of_nonneg _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg,
    Matrix.l2_opNorm_conjTranspose_mul_self, ← sq, sq_le_one_iff_abs_le_one, abs_of_nonneg (norm_nonneg _)]

private lemma phaseAverage_contraction {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℂ) (hA : (1 - Aᴴ * A).PosSemidef)
    (hB : (1 - Bᴴ * B).PosSemidef) (k : Fin 4) :
    (1 - (phaseAverage A B k)ᴴ * phaseAverage A B k).PosSemidef := by
  have hA' := (contraction_iff_norm_le_one A).mp hA
  have hB' := (contraction_iff_norm_le_one B).mp hB
  apply (contraction_iff_norm_le_one _).mpr
  rw [phaseAverage, norm_smul, norm_inv, Complex.norm_ofNat]
  have h := norm_add_le A (zPhase k • B)
  rw [norm_smul, phase_norm, one_mul] at h
  linarith

private lemma trace_mul_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (M X : Matrix n n ℂ) (hM : M.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (M * X).trace := by
  -- Move one square-root factor around the trace to make the traced matrix positive.
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [hR, Matrix.star_eq_conjTranspose, ← Matrix.trace_mul_cycle]
  exact (hX.mul_mul_conjTranspose_same R).trace_nonneg

private lemma trace_contraction_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (X : Matrix n n ℂ)
    (hA : (1 - Aᴴ * A).PosSemidef) (hX : X.PosSemidef) :
    (A * X * Aᴴ).trace ≤ X.trace := by
  have h := trace_mul_nonneg (1 - Aᴴ * A) X hA hX
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub] at h
  rw [Matrix.trace_mul_comm (A * X), ← Matrix.mul_assoc]
  exact sub_nonneg.mp h

private lemma kraus_posSemidef {K m n : Type*} [Fintype K] [Fintype m] [Fintype n]
    (E : K → Matrix m n ℂ) (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    (krausApply E X).PosSemidef := by
  exact Matrix.posSemidef_sum Finset.univ fun k _ => hX.mul_mul_conjTranspose_same (E k)

private lemma kraus_trace {K m n : Type*} [Fintype K] [Fintype m] [Fintype n]
    [DecidableEq n] (E : K → Matrix m n ℂ) (hE : IsKrausFamily E) (X : Matrix n n ℂ) :
    (krausApply E X).trace = X.trace := by
  calc
    (krausApply E X).trace = ∑ k, ((E k)ᴴ * E k * X).trace := by
      rw [krausApply, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.trace_mul_comm (E k * X), Matrix.mul_assoc]
    _ = X.trace := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, hE, Matrix.one_mul]

private lemma physTest_bounds {i j k l : Type*}
    [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    [DecidableEq i] [DecidableEq j] [DecidableEq k] [DecidableEq l]
    (ξ : Matrix i i ℂ) (hξ : ξ.PosSemidef) (hξtr : ξ.trace = 1)
    (M : Matrix l l ℂ) (hM : M.PosSemidef) (hMI : (1 - M).PosSemidef)
    (A : Matrix j i ℂ) (hA : (1 - Aᴴ * A).PosSemidef)
    (C : Matrix l k ℂ) (hC : (1 - Cᴴ * C).PosSemidef)
    (Φ : Superop j k) (hΦ : IsChannel Φ) :
    0 ≤ (M * C * Φ (A * ξ * Aᴴ) * Cᴴ).trace ∧
      (M * C * Φ (A * ξ * Aᴴ) * Cᴴ).trace ≤ 1 := by
  obtain ⟨_, E, hE, hΦE⟩ := hΦ
  let X := A * ξ * Aᴴ
  let Y := krausApply E X
  let Z := C * Y * Cᴴ
  have hX : X.PosSemidef := hξ.mul_mul_conjTranspose_same A
  have hY : Y.PosSemidef := kraus_posSemidef E X hX
  have hZ : Z.PosSemidef := hY.mul_mul_conjTranspose_same C
  rw [hΦE, Matrix.mul_assoc M, Matrix.mul_assoc M]
  change 0 ≤ (M * Z).trace ∧ (M * Z).trace ≤ 1
  refine ⟨trace_mul_nonneg M Z hM hZ, ?_⟩
  have hEffect := trace_mul_nonneg (1 - M) Z hMI hZ
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub] at hEffect
  calc
    (M * Z).trace ≤ Z.trace := sub_nonneg.mp hEffect
    _ ≤ Y.trace := trace_contraction_le C Y hC hY
    _ = X.trace := kraus_trace E hE X
    _ ≤ ξ.trace := trace_contraction_le A ξ hA hξ
    _ = 1 := hξtr

private lemma matrix_polarization {m n : Type*} [Fintype n]
    (A B : Matrix m n ℂ) (X : Matrix n n ℂ) :
    A * X * Bᴴ = ∑ k : Fin 4, zPhase k • (phaseAverage A B k * X * (phaseAverage A B k)ᴴ) := by
  -- Expand the four phases and compare coefficients of the four matrix products.
  have hz₀ : zPhase 0 = 1 := by simp [zPhase]
  have hz₁ : zPhase 1 = Complex.I := by simp [zPhase]
  have hz₂ : zPhase 2 = -1 := by exact Complex.I_sq
  have hz₃ : zPhase 3 = -Complex.I := by
    change Complex.I ^ 3 = -Complex.I
    rw [pow_succ, Complex.I_sq, neg_one_mul]
  have hTwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  simp only [Fin.sum_univ_four, phaseAverage, hz₀, hz₁, hz₂, hz₃, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Complex.star_def, map_inv₀, hTwo, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> norm_num [hTwo, Complex.I_sq]
  ring_nf
  norm_num [Complex.I_sq]

private noncomputable def sandwichLinear {m n : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun X := A * X * B
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

private lemma channel_linear {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Φ : Superop n m) (hΦ : IsChannel Φ) :
    ∃ F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ, ∀ X, Φ X = F X := by
  obtain ⟨_, E, _, hE⟩ := hΦ
  refine ⟨∑ k, sandwichLinear (E k) (E k)ᴴ, fun X => ?_⟩
  rw [hE, krausApply, LinearMap.sum_apply]
  rfl

private lemma double_polarization {i j k l : Type*}
    [Fintype i] [Fintype j] [Fintype k] [Fintype l]
    (M : Matrix l l ℂ) (C D : Matrix l k ℂ) (A B : Matrix j i ℂ) (ξ : Matrix i i ℂ)
    (F : Matrix j j ℂ →ₗ[ℂ] Matrix k k ℂ) :
    (M * C * F (A * ξ * Bᴴ) * Dᴴ).trace =
      ∑ x : Fin 4, ∑ y : Fin 4, (zPhase x * zPhase y) *
        physTest M C D F A B ξ (zPhase x) (zPhase y) := by
  -- Transport the prefix polarization through the channel and the suffix trace.
  let T := (Matrix.traceLinearMap l ℂ ℂ).comp (sandwichLinear (M * C) Dᴴ)
  change T (F (A * ξ * Bᴴ)) = _
  rw [matrix_polarization A B ξ, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, map_smul]
  let X := F (phaseAverage A B x * ξ * (phaseAverage A B x)ᴴ)
  change zPhase x * (M * C * X * Dᴴ).trace = _
  rw [Matrix.mul_assoc M, Matrix.mul_assoc M]
  let S := (Matrix.traceLinearMap l ℂ ℂ).comp (LinearMap.mulLeft ℂ M)
  change zPhase x * S (C * X * Dᴴ) = _
  -- Polarize the suffix with the channel output held fixed.
  rw [matrix_polarization C D X, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_smul]
  change zPhase x * (zPhase y * (M * (phaseAverage C D y * X * (phaseAverage C D y)ᴴ)).trace) =
    (zPhase x * zPhase y) * physTest M C D F A B ξ (zPhase x) (zPhase y)
  rw [← mul_assoc, ← Matrix.mul_assoc M, ← Matrix.mul_assoc M]
  rfl

end QSampVerif

open QSampVerif

theorem solution {ι₀ ι₁ ι₂ ι₃ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (ξ : Matrix ι₀ ι₀ ℂ) (hξ : ξ.PosSemidef) (hξtr : ξ.trace = 1)
    (M : Matrix ι₃ ι₃ ℂ) (hM : M.PosSemidef) (hMI : (1 - M).PosSemidef)
    (A B : Matrix ι₁ ι₀ ℂ) (hA : (1 - Aᴴ * A).PosSemidef) (hB : (1 - Bᴴ * B).PosSemidef)
    (C D : Matrix ι₃ ι₂ ℂ) (hC : (1 - Cᴴ * C).PosSemidef) (hD : (1 - Dᴴ * D).PosSemidef)
    (Φ : Bool → Superop ι₁ ι₂) (hΦ : ∀ b, IsChannel (Φ b))
    (η : Fin 4 → Fin 4 → ℝ) (_hη : ∀ k l, 0 ≤ η k l)
    (hp : ∀ k l, ‖physTest M C D (Φ false) A B ξ (zPhase k) (zPhase l) -
      physTest M C D (Φ true) A B ξ (zPhase k) (zPhase l)‖ ≤ η k l) :
    (∀ b k l, (physTest M C D (Φ b) A B ξ (zPhase k) (zPhase l)).im = 0 ∧
      0 ≤ (physTest M C D (Φ b) A B ξ (zPhase k) (zPhase l)).re ∧
      (physTest M C D (Φ b) A B ξ (zPhase k) (zPhase l)).re ≤ 1) ∧
    ‖Matrix.trace (M * C * (Φ false (A * ξ * Bᴴ) - Φ true (A * ξ * Bᴴ)) * Dᴴ)‖ ≤
      ∑ k, ∑ l, η k l := by
  constructor
  · intro b k l
    have hBounds := physTest_bounds ξ hξ hξtr M hM hMI (phaseAverage A B k)
      (phaseAverage_contraction A B hA hB k) (phaseAverage C D l)
      (phaseAverage_contraction C D hC hD l) (Φ b) (hΦ b)
    change 0 ≤ physTest M C D (Φ b) A B ξ (zPhase k) (zPhase l) ∧
      physTest M C D (Φ b) A B ξ (zPhase k) (zPhase l) ≤ 1 at hBounds
    exact ⟨(Complex.nonneg_iff.mp hBounds.1).2.symm, (Complex.nonneg_iff.mp hBounds.1).1,
      (Complex.le_def.mp hBounds.2).1.trans_eq Complex.one_re⟩
  · obtain ⟨F₀, hF₀⟩ := channel_linear (Φ false) (hΦ false)
    obtain ⟨F₁, hF₁⟩ := channel_linear (Φ true) (hΦ true)
    rw [show Φ false = ⇑F₀ from funext hF₀, show Φ true = ⇑F₁ from funext hF₁] at hp ⊢
    have hTest (k l : Fin 4) :
        physTest M C D (F₀ - F₁) A B ξ (zPhase k) (zPhase l) =
          physTest M C D F₀ A B ξ (zPhase k) (zPhase l) -
            physTest M C D F₁ A B ξ (zPhase k) (zPhase l) := by
      simp only [physTest, LinearMap.sub_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
    change ‖(M * C * (F₀ - F₁) (A * ξ * Bᴴ) * Dᴴ).trace‖ ≤ _
    rw [double_polarization]
    calc
      _ ≤ ∑ k : Fin 4, ‖∑ l : Fin 4, (zPhase k * zPhase l) *
          physTest M C D (F₀ - F₁) A B ξ (zPhase k) (zPhase l)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k, ∑ l, η k l := by
        apply Finset.sum_le_sum
        intro k _
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul, norm_mul, phase_norm, phase_norm, one_mul, one_mul, hTest]
        exact hp k l
