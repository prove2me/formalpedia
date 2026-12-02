-- Prove2me | solution 1 for GuanQinQDP.Restricted.compression
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:38:32.81342+00:00
-- url     : https://prove2.me/submissions/bbbcc412-bfc6-41aa-8233-d8dbaf066704

import Definitions.hex_27.hex_66.Def_GuanQinQDP_Restricted_Model

section
open QAlgorithms WildeQIT.EntBreaking

namespace GuanQinQDP.Dev.Compression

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

section aF

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

theorem aF_add (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (X Y : Matrix (I × C) (I × C) ℂ) :
    applyFirst Φ (X + Y) = applyFirst Φ X + applyFirst Φ Y := by
  ext p q
  simp only [applyFirst, Matrix.of_apply, Matrix.add_apply]
  rw [show (Matrix.of fun i i' => X (i, p.2) (i', q.2) + Y (i, p.2) (i', q.2)) =
    Matrix.of (fun i i' => X (i, p.2) (i', q.2)) + Matrix.of (fun i i' => Y (i, p.2) (i', q.2)) from rfl,
    map_add]
  rfl

theorem aF_smul (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (c : ℂ) (X : Matrix (I × C) (I × C) ℂ) :
    applyFirst Φ (c • X) = c • applyFirst Φ X := by
  ext p q
  simp only [applyFirst, Matrix.of_apply, Matrix.smul_apply]
  rw [show (Matrix.of fun i i' => c • X (i, p.2) (i', q.2)) =
    c • Matrix.of (fun i i' => X (i, p.2) (i', q.2)) from rfl, map_smul]
  rfl

noncomputable def aFL (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) :
    Matrix (I × C) (I × C) ℂ →ₗ[ℂ] Matrix (I × C) (I × C) ℂ where
  toFun := applyFirst Φ
  map_add' := aF_add Φ
  map_smul' := aF_smul Φ

theorem aFL_apply (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (X : Matrix (I × C) (I × C) ℂ) :
    aFL Φ X = applyFirst Φ X := rfl

theorem aF_psd (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (hΦ : IsQuantumChannel Φ)
    (X : Matrix (I × C) (I × C) ℂ) (hX : X.PosSemidef) : (applyFirst Φ X).PosSemidef := by
  classical
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let Y : Matrix (Fin (Fintype.card C) × I) (Fin (Fintype.card C) × I) ℂ :=
    X.submatrix (fun p => (p.2, e.symm p.1)) (fun p => (p.2, e.symm p.1))
  have h := hΦ.1 _ Y (hX.submatrix _)
  have h2 := h.submatrix (fun p : I × C => (e p.2, p.1))
  convert h2 using 1
  ext ⟨i, c⟩ ⟨j, c'⟩
  simp [applyFirst, idTensorSuperop, Y]

theorem aF_trace (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (hΦ : IsQuantumChannel Φ)
    (X : Matrix (I × C) (I × C) ℂ) : (applyFirst Φ X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, applyFirst, Matrix.of_apply, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have := hΦ.2 (Matrix.of fun i i' => X (i, r) (i', r))
  simpa [Matrix.trace] using this

theorem kron_entry (Q Q' : Matrix C C ℂ) (X : Matrix (I × C) (I × C) ℂ) (i i' : I) (r r' : C) :
    (Matrix.kronecker (1 : Matrix I I ℂ) Q * X * Matrix.kronecker (1 : Matrix I I ℂ) Q') (i, r) (i', r') =
      ∑ a, ∑ b, Q r a * X (i, a) (i', b) * Q' b r' := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

theorem aF_kron (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (Q Q' : Matrix C C ℂ)
    (X : Matrix (I × C) (I × C) ℂ) :
    applyFirst Φ (Matrix.kronecker (1 : Matrix I I ℂ) Q * X * Matrix.kronecker (1 : Matrix I I ℂ) Q') =
      Matrix.kronecker (1 : Matrix I I ℂ) Q * applyFirst Φ X *
        Matrix.kronecker (1 : Matrix I I ℂ) Q' := by
  ext ⟨i, r⟩ ⟨j, r'⟩
  rw [kron_entry]
  have h : (Matrix.of fun i i' => (Matrix.kronecker (1 : Matrix I I ℂ) Q * X *
      Matrix.kronecker (1 : Matrix I I ℂ) Q') (i, r) (i', r')) =
      ∑ a, ∑ b, (Q r a * Q' b r') • (Matrix.of fun i i' => X (i, a) (i', b)) := by
    ext i i'
    rw [Matrix.of_apply, kron_entry]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [applyFirst, Matrix.of_apply]
  rw [h]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end aF

section schmidt

variable {C : Type} [Fintype C] [DecidableEq C]

theorem schmidt (ψ : Qubit × C → ℂ) :
    ∃ s : ℕ, s ≤ 2 ∧ ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 ∧
      ∀ i c, ∑ c', (V * Vᴴ) c c' * ψ (i, c') = ψ (i, c) := by
  let f : Qubit → EuclideanSpace ℂ C := fun i => WithLp.toLp 2 (fun c => ψ (i, c))
  let W : Submodule ℂ (EuclideanSpace ℂ C) := Submodule.span ℂ (Set.range f)
  have hdim : Module.finrank ℂ W ≤ 2 := by
    have : Set.finrank ℂ (Set.range f) ≤ Fintype.card Qubit := finrank_range_le_card (R := ℂ) f
    exact this.trans (by simp)
  let b := stdOrthonormalBasis ℂ W
  refine ⟨Module.finrank ℂ W, hdim, Matrix.of fun c j => (b j : EuclideanSpace ℂ C) c, ?_, ?_⟩
  · ext j k
    have h := orthonormal_iff_ite.mp b.orthonormal j k
    rw [show inner ℂ (b j) (b k) = inner ℂ (b j : EuclideanSpace ℂ C) (b k : EuclideanSpace ℂ C) from rfl] at h
    simp only [PiLp.inner_apply, RCLike.inner_apply] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_comm]
  · intro i c
    have hw : f i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hs := b.sum_repr' ⟨f i, hw⟩
    have hc := congrArg (fun x : W => (x : EuclideanSpace ℂ C).ofLp c) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply] at hc
    have hin : ∀ x, inner ℂ (b x) (⟨f i, hw⟩ : W) =
        ∑ c', ψ (i, c') * (starRingEnd ℂ) ((b x : EuclideanSpace ℂ C).ofLp c') := by
      intro x
      rw [show inner ℂ (b x) (⟨f i, hw⟩ : W) = inner ℂ (b x : EuclideanSpace ℂ C) (f i) from rfl]
      simp only [PiLp.inner_apply, RCLike.inner_apply]
      rfl
    simp only [hin] at hc
    have hf : (f i).ofLp c = ψ (i, c) := rfl
    rw [hf] at hc
    rw [← hc]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c' _ => ?_
    simp only [Complex.star_def]
    ring

end schmidt

section pure

variable {C : Type} [Fintype C] [DecidableEq C]

def pureM {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec ψ (star ψ)

theorem pureM_apply {ι : Type} (ψ : ι → ℂ) (a b : ι) : pureM ψ a b = ψ a * star (ψ b) := rfl

theorem pureM_density {ι : Type} [Fintype ι] (ψ : ι → ℂ) (hψ : ∑ a, star (ψ a) * ψ a = 1) :
    IsDensityMatrix (pureM ψ) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
  simp only [Matrix.trace, Matrix.diag, pureM_apply]
  rw [← hψ]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem pure_supported (P : Matrix C C ℂ) (hPh : Pᴴ = P) (ψ : Qubit × C → ℂ)
    (hP : ∀ i c, ∑ c', P c c' * ψ (i, c') = ψ (i, c)) :
    Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) P * pureM ψ * Matrix.kronecker (1 : Matrix Qubit Qubit ℂ) P =
      pureM ψ := by
  ext ⟨i, r⟩ ⟨i', r'⟩
  rw [kron_entry]
  have h2 : ∑ b, star (ψ (i', b)) * P b r' = star (ψ (i', r')) := by
    rw [← hP i' r', star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul', mul_comm]
    congr 1
    have := congr_fun (congr_fun hPh r') b
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at this
    rw [← this]
    exact (Complex.conj_conj _).symm
  have h3 : ∑ a, ∑ b, P r a * pureM ψ (i, a) (i', b) * P b r' =
      (∑ a, P r a * ψ (i, a)) * ∑ b, star (ψ (i', b)) * P b r' := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [pureM_apply, Pi.star_apply]
    ring
  rw [h3, h2, hP i r, pureM_apply]

theorem pure_step (Φ : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ) (ψ : Qubit × C → ℂ) :
    ∃ s : ℕ, s ≤ 2 ∧ ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 ∧
      SupportedOn V (pureM ψ) ∧ SupportedOn V (applyFirst Φ (pureM ψ)) := by
  obtain ⟨s, hs, V, hV, hP⟩ := schmidt ψ
  refine ⟨s, hs, V, hV, ?_, ?_⟩
  · refine pure_supported (V * Vᴴ) ?_ ψ hP
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · have h := pure_supported (V * Vᴴ) (by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]) ψ hP
    unfold SupportedOn
    rw [← aF_kron, h]

theorem decomp {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : IsDensityMatrix X) :
    ∃ (d : ι → ℝ) (u : ι → ι → ℂ), (∀ k, 0 ≤ d k) ∧ ∑ k, d k = 1 ∧
      (∀ k, ∑ a, star (u k a) * u k a = 1) ∧ X = ∑ k, (d k : ℂ) • pureM (u k) := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec X hX.1.isHermitian
  refine ⟨fun k => hX.1.isHermitian.eigenvalues k, fun k a => U a k,
    fun k => hX.1.eigenvalues_nonneg k, ?_, ?_, ?_⟩
  · have h := hX.1.isHermitian.trace_eq_sum_eigenvalues
    have h2 := (hX.2.symm.trans h).symm
    exact Complex.ofReal_injective (by simpa using h2)
  · intro k
    have h1 := congr_fun (congr_fun hU1 k) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
  · ext a b
    conv_lhs => rw [hs]
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply, Finset.sum_ite_eq,
      pureM_apply, Matrix.sum_apply, mul_comm, mul_left_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem unit_le {ι : Type} [Fintype ι] (u : ι → ℂ) (hu : ∑ a, star (u a) * u a = 1) (a : ι) :
    ‖u a‖ ≤ 1 := by
  have h1 : ∑ a, ‖u a‖ ^ 2 = 1 := by
    have := congrArg Complex.re hu
    simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul', Complex.one_re, ← Complex.ofReal_pow,
      Complex.ofReal_re] at this
    exact this
  have h2 : ‖u a‖ ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun a => ‖u a‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ a)
  nlinarith [norm_nonneg (u a)]

theorem entry_le {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : IsDensityMatrix X)
    (a b : ι) : ‖X a b‖ ≤ 1 := by
  obtain ⟨d, u, hd0, hd1, hu, hXe⟩ := decomp X hX
  have : X a b = ∑ k, (d k : ℂ) * (u k a * star (u k b)) := by
    conv_lhs => rw [hXe]
    simp [Matrix.sum_apply, pureM_apply]
  rw [this]
  calc ‖∑ k, (d k : ℂ) * (u k a * star (u k b))‖ ≤ ∑ k, ‖(d k : ℂ) * (u k a * star (u k b))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k, d k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hd0 k)]
        have h1 := unit_le (u k) (hu k) a
        have h2 := unit_le (u k) (hu k) b
        have h3 : ‖u k a‖ * ‖u k b‖ ≤ 1 := by nlinarith [norm_nonneg (u k a), norm_nonneg (u k b)]
        nlinarith [hd0 k]
    _ = 1 := hd1

theorem pv_bound {ι : Type} [Fintype ι] [DecidableEq ι] (T ρ σ : Matrix ι ι ℂ) (γ : ℝ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |pairValue T ρ σ γ| ≤ (∑ a, ∑ b, ‖T a b‖) * (1 + |γ|) := by
  unfold pairValue
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := entry_le ρ hρ b a
  have h2 := entry_le σ hσ b a
  nlinarith [abs_nonneg γ, norm_nonneg (σ b a)]

theorem pv_decomp {ι : Type} [Fintype ι] {n : Type} [Fintype n] (T : Matrix ι ι ℂ) (γ : ℝ)
    (L1 L2 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (d : n → ℝ) (P : n → Matrix ι ι ℂ) :
    pairValue T (L1 (∑ k, (d k : ℂ) • P k)) (L2 (∑ k, (d k : ℂ) • P k)) γ =
      ∑ k, d k * pairValue T (L1 (P k)) (L2 (P k)) γ := by
  simp only [map_sum, map_smul]
  unfold pairValue
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem pick {ι : Type} [Fintype ι] {n : Type} [Fintype n] (T : Matrix ι ι ℂ) (γ : ℝ)
    (L1 L2 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (d : n → ℝ) (P : n → Matrix ι ι ℂ)
    (hd0 : ∀ k, 0 ≤ d k) (hd1 : ∑ k, d k = 1) :
    ∃ k, pairValue T (L1 (∑ k, (d k : ℂ) • P k)) (L2 (∑ k, (d k : ℂ) • P k)) γ ≤
      pairValue T (L1 (P k)) (L2 (P k)) γ := by
  rw [pv_decomp]
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  set x := ∑ k, d k * pairValue T (L1 (P k)) (L2 (P k)) γ with hx
  obtain ⟨k0, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hd1]; exact one_ne_zero : ∑ k, d k ≠ 0)
  have hpos : 0 < d k0 := lt_of_le_of_ne (hd0 k0) (Ne.symm hk0.2)
  have : x < ∑ k, d k * x := by
    rw [hx]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hcon k).le (hd0 k)
    · exact mul_lt_mul_of_pos_left (hcon k0) hpos
  rw [← Finset.sum_mul, hd1, one_mul] at this
  exact lt_irrefl _ this

end pure

theorem aF_density {C : Type} [Fintype C] [DecidableEq C]
    (Φ : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ) (hΦ : IsQuantumChannel Φ)
    (X : Matrix (Qubit × C) (Qubit × C) ℂ) (hX : IsDensityMatrix X) :
    IsDensityMatrix (applyFirst Φ X) :=
  ⟨aF_psd Φ hΦ X hX.1, by rw [aF_trace Φ hΦ]; exact hX.2⟩

end GuanQinQDP.Dev.Compression

namespace GuanQinQDP.Restricted

open GuanQinQDP.Dev.Compression
open scoped Matrix

theorem chk_compression {C K : Type} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype K]
    [DecidableEq K] (A : Matrix (Qubit × C) (Qubit × C) ℂ →ₗ[ℂ] Matrix K K ℂ)
    (hA : IsQuantumChannel A) (γ : ℝ) (hγ : 1 ≤ γ) (M : Matrix K K ℂ) (hM : IsEffect M) :
    sSup {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          x = pairValue (pullback A M) ρ σ γ} =
      sSup {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          (∃ s : ℕ, s ≤ 2 ∧ ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 ∧
            SupportedOn V ρ ∧ SupportedOn V σ) ∧
          x = pairValue (pullback A M) ρ σ γ} := by
  set T := pullback A M with hT
  set S1 := {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          x = pairValue T ρ σ γ} with hS1
  set S2 := {x | ∃ ρ σ : Matrix (Qubit × C) (Qubit × C) ℂ,
        IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ NeighborFirst ρ σ ∧
          (∃ s : ℕ, s ≤ 2 ∧ ∃ V : Matrix C (Fin s) ℂ, Vᴴ * V = 1 ∧
            SupportedOn V ρ ∧ SupportedOn V σ) ∧
          x = pairValue T ρ σ γ} with hS2
  have hb1 : BddAbove S1 := by
    refine ⟨(∑ a, ∑ b, ‖T a b‖) * (1 + |γ|), ?_⟩
    rintro x ⟨ρ, σ, hρ, hσ, -, rfl⟩
    exact (le_abs_self _).trans (pv_bound T ρ σ γ hρ hσ)
  have hsub : S2 ⊆ S1 := by
    rintro x ⟨ρ, σ, hρ, hσ, hn, -, hx⟩
    exact ⟨ρ, σ, hρ, hσ, hn, hx⟩
  have hb2 : BddAbove S2 := hb1.mono hsub
  have ne1 : S1.Nonempty := by
    obtain ⟨c0⟩ := ‹Nonempty C›
    let ψ : Qubit × C → ℂ := fun a => if a = (0, c0) then 1 else 0
    have hψ : ∑ a, star (ψ a) * ψ a = 1 := by simp [ψ]
    exact ⟨_, pureM ψ, pureM ψ, pureM_density ψ hψ, pureM_density ψ hψ,
      neighborFirst_refl _, rfl⟩
  have key : ∀ x ∈ S1, ∃ y ∈ S2, x ≤ y := by
    rintro x ⟨ρ, σ, hρ, hσ, ⟨Φ, hΦ, hn⟩, rfl⟩
    rcases hn with h | h
    · subst h
      obtain ⟨d, u, hd0, hd1, hu, hρe⟩ := decomp ρ hρ
      obtain ⟨k, hk⟩ := pick T γ LinearMap.id (aFL Φ) d (fun k => pureM (u k)) hd0 hd1
      rw [← hρe] at hk
      simp only [LinearMap.id_apply, aFL_apply] at hk
      obtain ⟨s, hs, V, hV, h1, h2⟩ := pure_step Φ (u k)
      exact ⟨_, ⟨pureM (u k), applyFirst Φ (pureM (u k)), pureM_density _ (hu k),
        aF_density Φ hΦ _ (pureM_density _ (hu k)), ⟨Φ, hΦ, Or.inl rfl⟩,
        ⟨s, hs, V, hV, h1, h2⟩, rfl⟩, hk⟩
    · subst h
      obtain ⟨d, u, hd0, hd1, hu, hσe⟩ := decomp σ hσ
      obtain ⟨k, hk⟩ := pick T γ (aFL Φ) LinearMap.id d (fun k => pureM (u k)) hd0 hd1
      rw [← hσe] at hk
      simp only [LinearMap.id_apply, aFL_apply] at hk
      obtain ⟨s, hs, V, hV, h1, h2⟩ := pure_step Φ (u k)
      exact ⟨_, ⟨applyFirst Φ (pureM (u k)), pureM (u k),
        aF_density Φ hΦ _ (pureM_density _ (hu k)), pureM_density _ (hu k),
        ⟨Φ, hΦ, Or.inr rfl⟩, ⟨s, hs, V, hV, h2, h1⟩, rfl⟩, hk⟩
  have ne2 : S2.Nonempty := by
    obtain ⟨x, hx⟩ := ne1
    obtain ⟨y, hy, -⟩ := key x hx
    exact ⟨y, hy⟩
  refine le_antisymm ?_ (csSup_le_csSup hb1 ne2 hsub)
  refine csSup_le ne1 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := key x hx
  exact hxy.trans (le_csSup hb2 hy)

end GuanQinQDP.Restricted
end

theorem solution : type_of% @GuanQinQDP.Restricted.chk_compression := @GuanQinQDP.Restricted.chk_compression
