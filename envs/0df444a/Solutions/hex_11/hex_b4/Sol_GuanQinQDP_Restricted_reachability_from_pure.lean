-- Prove2me | solution 1 for GuanQinQDP.Restricted.reachability_from_pure
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:14:56.645013+00:00
-- url     : https://prove2.me/submissions/037d2f87-4471-4c46-a71e-6070bafed30f

import Definitions.hex_27.hex_66.Def_GuanQinQDP_Restricted_Model

section
open QAlgorithms WildeQIT.EntBreaking

namespace GuanQinQDP.Dev.Reach

open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder

theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this

theorem factor {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (h : σ.PosSemidef) :
    ∃ B : Matrix n n ℂ, σ = Bᴴ * B := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec σ h.isHermitian
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (h.isHermitian.eigenvalues i) : ℝ) : ℂ)) with hDdef
  have hD : Dᴴ * D = Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hDdef, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  calc σ = U * (Dᴴ * D) * Uᴴ := by rw [hD, ← hs]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by simp [Matrix.mul_assoc]

theorem conj_mul {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (hU : Uᴴ * U = 1)
    (a b : n → ℂ) :
    (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ) =
      U * Matrix.diagonal (fun i => a i * b i) * Uᴴ := by
  calc (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ)
      = U * Matrix.diagonal a * (Uᴴ * U) * Matrix.diagonal b * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]

theorem ginv {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ G : Matrix n n ℂ, Gᴴ = G ∧ H * G * H = H ∧ G * H * G = G := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec H hH
  set d : n → ℂ := fun i => ((hH.eigenvalues i : ℝ) : ℂ) with hd
  have hd1 : ∀ i, d i * (d i)⁻¹ * d i = d i := by
    intro i; by_cases h : d i = 0 <;> simp [h]
  have hd2 : ∀ i, (d i)⁻¹ * d i * (d i)⁻¹ = (d i)⁻¹ := by
    intro i; by_cases h : d i = 0 <;> simp [h]
  refine ⟨U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᴴ, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    congr 1
    funext i
    simp [hd]
  · conv_lhs => rw [hs]
    rw [conj_mul U hU1, conj_mul U hU1]
    conv_rhs => rw [hs]
    simp only [hd1]
  · conv_lhs => rw [hs]
    rw [conj_mul U hU1, conj_mul U hU1]
    simp only [hd2]

noncomputable def kraus {I κ : Type} [Fintype I] [Fintype κ] (K : κ → Matrix I I ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ∑ k, (LinearMap.mulLeft ℂ (K k)) ∘ₗ (LinearMap.mulRight ℂ (K k)ᴴ)

theorem kraus_apply {I κ : Type} [Fintype I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (X : Matrix I I ℂ) : kraus K X = ∑ k, K k * X * (K k)ᴴ := by
  simp [kraus, LinearMap.sum_apply, Matrix.mul_assoc]

theorem kraus_trace {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) (X : Matrix I I ℂ) : (kraus K X).trace = X.trace := by
  rw [kraus_apply, Matrix.trace_sum]
  have : ∀ k, (K k * X * (K k)ᴴ).trace = ((K k)ᴴ * K k * X).trace := by
    intro k
    rw [Matrix.trace_mul_comm (K k * X), Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

theorem kraus_idTensor {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (r : ℕ) (X : Matrix (Fin r × I) (Fin r × I) ℂ) :
    idTensorSuperop (⇑(kraus K)) X =
      ∑ k, Matrix.kronecker (1 : Matrix (Fin r) (Fin r) ℂ) (K k) * X *
        (Matrix.kronecker (1 : Matrix (Fin r) (Fin r) ℂ) (K k))ᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [idTensorSuperop, Matrix.of_apply, kraus_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_ite_eq, ite_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem kraus_cp {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ) :
    QAlgorithms.Entanglement.IsCompletelyPositive (kraus K) := by
  intro r X hX
  rw [kraus_idTensor]
  exact Matrix.posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same _

theorem kraus_applyFirst {I R κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (ψ : EuclideanSpace ℂ (I × R)) (p q : I × R) :
    applyFirst (kraus K) (pureDensity ψ) p q =
      ∑ k, (∑ j, K k p.1 j * ψ (j, p.2)) * (starRingEnd ℂ) (∑ j, K k q.1 j * ψ (j, q.2)) := by
  simp only [applyFirst, Matrix.of_apply, kraus_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, pureDensity, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def]
  ring

theorem sum_zero {ι n m : Type} [Fintype ι] [Fintype n] [Fintype m] (N : ι → Matrix n m ℂ)
    (h : ∑ k, (N k)ᴴ * N k = 0) (k : ι) : N k = 0 := by
  have h1 : ∀ k, 0 ≤ ((N k)ᴴ * N k).trace := fun k =>
    (Matrix.posSemidef_conjTranspose_mul_self (N k)).trace_nonneg
  have h2 : ∑ k, ((N k)ᴴ * N k).trace = 0 := by
    rw [← Matrix.trace_sum, h, Matrix.trace_zero]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h1 k)).mp h2 k (Finset.mem_univ k)
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h3

theorem key {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    {ι : Type} [Fintype ι]
    (Ψ : Matrix I R ℂ) (A : ι → Matrix I R ℂ) (hH : ∑ k, (A k)ᴴ * A k = Ψᴴ * Ψ) :
    ∃ K : ι → Matrix I I ℂ, ∃ P : Matrix I I ℂ, (∀ k, K k * Ψ = A k) ∧
      ∑ k, (K k)ᴴ * K k = P ∧ Pᴴ = P ∧ P * P = P ∧ P * Ψ = Ψ := by
  obtain ⟨Gp, hG1, hG2, hG3⟩ := ginv (Ψᴴ * Ψ) (Matrix.isHermitian_conjTranspose_mul_self Ψ)
  have hHh : (Ψᴴ * Ψ)ᴴ = Ψᴴ * Ψ := Matrix.isHermitian_conjTranspose_mul_self Ψ
  have hz : (1 - Gp * (Ψᴴ * Ψ))ᴴ * (Ψᴴ * Ψ) = 0 := by
    generalize Ψᴴ * Ψ = H at hHh hG2 hG3 ⊢
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hHh, hG1,
      Matrix.sub_mul, Matrix.one_mul, hG2, sub_self]
  have hQA : ∀ k, A k * (1 - Gp * (Ψᴴ * Ψ)) = 0 := by
    apply sum_zero (fun k => A k * (1 - Gp * (Ψᴴ * Ψ)))
    have e : ∀ k, (A k * (1 - Gp * (Ψᴴ * Ψ)))ᴴ * (A k * (1 - Gp * (Ψᴴ * Ψ))) =
        (1 - Gp * (Ψᴴ * Ψ))ᴴ * ((A k)ᴴ * A k) * (1 - Gp * (Ψᴴ * Ψ)) := by
      intro k; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hH, hz, Matrix.zero_mul]
  have hQΨ : Ψ * (1 - Gp * (Ψᴴ * Ψ)) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    have e : (Ψ * (1 - Gp * (Ψᴴ * Ψ)))ᴴ * (Ψ * (1 - Gp * (Ψᴴ * Ψ))) =
        (1 - Gp * (Ψᴴ * Ψ))ᴴ * (Ψᴴ * Ψ) * (1 - Gp * (Ψᴴ * Ψ)) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, hz, Matrix.zero_mul]
  have hQA' : ∀ k, A k * (Gp * (Ψᴴ * Ψ)) = A k := fun k => by
    have := hQA k
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hQΨ' : Ψ * (Gp * (Ψᴴ * Ψ)) = Ψ := by
    have := hQΨ
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  refine ⟨fun k => A k * Gp * Ψᴴ, Ψ * Gp * Ψᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have : A k * Gp * Ψᴴ * Ψ = A k * (Gp * (Ψᴴ * Ψ)) := by simp only [Matrix.mul_assoc]
    rw [this, hQA']
  · have e : ∀ k, (A k * Gp * Ψᴴ)ᴴ * (A k * Gp * Ψᴴ) = Ψ * Gp * ((A k)ᴴ * A k) * (Gp * Ψᴴ) := by
      intro k; simp only [Matrix.conjTranspose_mul, hG1, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    simp_rw [e]
    have e2 : ∑ k, Ψ * Gp * ((A k)ᴴ * A k) * (Gp * Ψᴴ) = Ψ * Gp * (∑ k, (A k)ᴴ * A k) * (Gp * Ψᴴ) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [e2, hH]
    calc Ψ * Gp * (Ψᴴ * Ψ) * (Gp * Ψᴴ) = Ψ * (Gp * (Ψᴴ * Ψ) * Gp) * Ψᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Ψ * Gp * Ψᴴ := by rw [hG3]
  · simp only [Matrix.conjTranspose_mul, hG1, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  · calc Ψ * Gp * Ψᴴ * (Ψ * Gp * Ψᴴ) = Ψ * (Gp * (Ψᴴ * Ψ) * Gp) * Ψᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Ψ * Gp * Ψᴴ := by rw [hG3]
  · calc Ψ * Gp * Ψᴴ * Ψ = Ψ * (Gp * (Ψᴴ * Ψ)) := by simp only [Matrix.mul_assoc]
      _ = Ψ := hQΨ'

end GuanQinQDP.Dev.Reach

namespace GuanQinQDP.Restricted

open GuanQinQDP.Dev.Reach
open scoped Matrix ComplexOrder

theorem chk_reachability_from_pure {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    (ρ σ : Matrix (I × R) (I × R) ℂ) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hpure : ∃ ψ : EuclideanSpace ℂ (I × R), ρ = pureDensity ψ)
    (hmarg : traceLeft ρ = traceLeft σ) :
    ∃ Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ, IsQuantumChannel Φ ∧ σ = applyFirst Φ ρ := by
  classical
  obtain ⟨ψ, rfl⟩ := hpure
  obtain ⟨B, hB⟩ := factor σ hσ.1
  have hσe : ∀ p q, σ p q = ∑ k, (starRingEnd ℂ) (B k p) * B k q := by
    intro p q
    rw [hB]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Matrix I R ℂ, ∀ i r, Ψ i r = ψ (i, r) :=
    ⟨Matrix.of fun i r => ψ (i, r), fun _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : I × R → Matrix I R ℂ, ∀ k i r, A k i r = (starRingEnd ℂ) (B k (i, r)) :=
    ⟨fun k => Matrix.of fun i r => (starRingEnd ℂ) (B k (i, r)), fun _ _ _ => rfl⟩
  have hH : ∑ k, (A k)ᴴ * A k = Ψᴴ * Ψ := by
    ext r r'
    have h1 := congr_fun (congr_fun hmarg r') r
    simp only [traceLeft, Matrix.of_apply, pureDensity, hσe] at h1
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hA, hΨ,
      Complex.star_def, Complex.conj_conj]
    rw [Finset.sum_comm]
    simp only [mul_comm] at h1 ⊢
    exact h1.symm
  obtain ⟨K, P, hK1, hK2, hP1, hP2, hP3⟩ := key Ψ A hH
  let Kf : Option (I × R) → Matrix I I ℂ := fun o => Option.elim o (1 - P) K
  have hsum : ∑ o, (Kf o)ᴴ * Kf o = 1 := by
    rw [Fintype.sum_option]
    simp only [Kf, Option.elim]
    have h' : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2]
      simp only [Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hK2, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP1, h', sub_add_cancel]
  refine ⟨kraus Kf, ⟨kraus_cp Kf, kraus_trace Kf hsum⟩, ?_⟩
  ext p q
  rw [kraus_applyFirst, Fintype.sum_option]
  have hv : ∀ o (i : I) (r : R), ∑ j, Kf o i j * ψ (j, r) = (Kf o * Ψ) i r := by
    intro o i r
    simp [Matrix.mul_apply, hΨ]
  simp only [hv]
  have h0 : (Kf none * Ψ) = 0 := by
    simp only [Kf, Option.elim]
    rw [Matrix.sub_mul, Matrix.one_mul, hP3, sub_self]
  have hk : ∀ k, (Kf (some k) * Ψ) = A k := fun k => hK1 k
  simp only [h0, hk, Matrix.zero_apply, map_zero, mul_zero, zero_add, hA, Complex.conj_conj, hσe]

end GuanQinQDP.Restricted
end

theorem solution : type_of% @GuanQinQDP.Restricted.chk_reachability_from_pure := @GuanQinQDP.Restricted.chk_reachability_from_pure
