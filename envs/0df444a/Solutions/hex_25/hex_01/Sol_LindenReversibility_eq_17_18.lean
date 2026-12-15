-- Prove2me | solution 1 for LindenReversibility.eq_17_18
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:01:00.649579+00:00
-- url     : https://prove2.me/submissions/19fa1a31-d52b-4888-b9c6-b10ab283222e

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_9e.hex_61.Def_LindenReversibility_liftB
import Definitions.hex_9a.hex_6f.Def_LindenReversibility_liftC
import Definitions.hex_db.hex_0a.Def_LindenReversibility_IsKrausFamily
import Definitions.hex_d9.hex_50.Def_LindenReversibility_entA

open QAlgorithms (act traceRight pureDensity)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open scoped Matrix ENNReal ComplexOrder

noncomputable section

namespace LREnt

lemma uL {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma uR {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma trace_cfc_herm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    ((cfc φ A).trace).re = ∑ i, φ (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp [Matrix.trace_diagonal]

lemma entropy_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X.IsHermitian) : entropy X = ∑ i, Real.negMulLog (hX.eigenvalues i) := by
  unfold entropy
  rw [trace_cfc_herm X hX, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.negMulLog]

lemma spec' {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [← Matrix.star_eq_conjTranspose]
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

lemma mono {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (hB : B ∈ doublyStochastic ℝ ι)
    (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ i, Real.negMulLog (x i) ≤ ∑ i, Real.negMulLog (B.mulVec x i) := by
  have hrow : ∀ i, ∑ j, B i j • Real.negMulLog (x j) ≤ Real.negMulLog (B.mulVec x i) := by
    intro i
    have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun j => B i j)
      (p := x) (fun j _ => nonneg_of_mem_doublyStochastic hB)
      (sum_row_of_mem_doublyStochastic hB i) (fun j _ => Set.mem_Ici.2 (hx j))
    simpa [Matrix.mulVec, dotProduct] using this
  calc ∑ j, Real.negMulLog (x j) = ∑ i, ∑ j, B i j • Real.negMulLog (x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hB j, one_smul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i

lemma ds_of_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (hG : G ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.of fun i j => Complex.normSq (G i j)) ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => Complex.normSq_nonneg _, fun i => ?_, fun j => ?_⟩
  · have h := congrFun (congrFun (uR hG) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h2 := congrArg Complex.re h
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h2
    rw [← h2]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; rfl
  · have h := congrFun (congrFun (uL hG) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h2 := congrArg Complex.re h
    simp only [Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at h2
    rw [← h2]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]; rfl

lemma diag_conj_re {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) (d : ι → ℝ)
    (i : ι) :
    ((G * Matrix.diagonal (fun j => (d j : ℂ)) * Gᴴ) i i).re =
      ∑ j, Complex.normSq (G i j) * d j := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have : G i j * (d j : ℂ) * star (G i j) = ((Complex.normSq (G i j) * d j : ℝ) : ℂ) := by
    rw [mul_comm (G i j), mul_assoc, Complex.star_def, Complex.mul_conj]; push_cast; ring
  rw [this, Complex.ofReal_re]

lemma diag_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.PosSemidef)
    (V : Matrix ι ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) :
    entropy X ≤ ∑ i, Real.negMulLog ((Vᴴ * X * V) i i).re := by
  have hH := hX.1
  set W : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hW : W ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  set G := Vᴴ * W
  have hG : G ∈ Matrix.unitaryGroup ι ℂ := by
    have : Vᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose] using uL hV
    exact Submonoid.mul_mem _ this hW
  have hXe : Vᴴ * X * V = G * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Gᴴ := by
    conv_lhs => rw [spec' X hH]
    simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rfl
  rw [entropy_eq X hH, hXe]
  have := mono _ (ds_of_unitary G hG) hH.eigenvalues (fun j => hX.eigenvalues_nonneg j)
  refine this.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_conj_re]; rfl

lemma concave_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (ρ : Fin n → Matrix ι ι ℂ) (hρ : ∀ k, (ρ k).PosSemidef) :
    ∑ k, p k * entropy (ρ k) ≤ entropy (∑ k, (p k : ℂ) • ρ k) := by
  set R := ∑ k, (p k : ℂ) • ρ k with hRdef
  have hR : R.PosSemidef := Matrix.posSemidef_sum _ fun k _ =>
    (hρ k).smul (by exact_mod_cast hp0 k)
  have hH := hR.1
  set V : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have e1 : Vᴴ * R * V = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    conv_lhs => rw [spec' R hH]
    simp only [V, Matrix.mul_assoc, uR hV, Matrix.mul_one]
    rw [← Matrix.mul_assoc, uL hV, Matrix.one_mul, Matrix.mul_one]
  have hdiag : ∀ i, hH.eigenvalues i = ∑ k, p k * ((Vᴴ * ρ k * V) i i).re := by
    intro i
    have := congrArg Complex.re (congrFun (congrFun e1 i) i)
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re] at this
    rw [← this, hRdef, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.sum_apply]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]
  have hd0 : ∀ k i, 0 ≤ ((Vᴴ * ρ k * V) i i).re := fun k i => by
    have := ((hρ k).conjTranspose_mul_mul_same V).diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp this).1
  rw [entropy_eq R hH]
  calc ∑ k, p k * entropy (ρ k)
      ≤ ∑ k, p k * ∑ i, Real.negMulLog ((Vᴴ * ρ k * V) i i).re :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (diag_ge (ρ k) (hρ k) V hV) (hp0 k)
    _ = ∑ i, ∑ k, p k * Real.negMulLog ((Vᴴ * ρ k * V) i i).re := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, Real.negMulLog (hH.eigenvalues i) := Finset.sum_le_sum fun i _ => by
        rw [hdiag i]
        have := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := p)
          (p := fun k => ((Vᴴ * ρ k * V) i i).re) (fun k _ => hp0 k) hp1
          (fun k _ => Set.mem_Ici.2 (hd0 k i))
        simpa [smul_eq_mul] using this

lemma entropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X.PosSemidef) (htr : X.trace.re ≤ 1) : 0 ≤ entropy X := by
  rw [entropy_eq X hX.1]
  have hsum : ∑ i, hX.1.eigenvalues i = X.trace.re := by
    rw [hX.1.trace_eq_sum_eigenvalues]; simp
  refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hX.eigenvalues_nonneg i) ?_
  calc hX.1.eigenvalues i ≤ ∑ j, hX.1.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ ≤ 1 := hsum ▸ htr

end LREnt

namespace LRRes

def resh {A D : Type*} (φ : EuclideanSpace ℂ (A × D)) : Matrix A D ℂ :=
  Matrix.of fun a d => φ (a, d)

lemma tr_pd {A D : Type*} [Fintype D] (φ : EuclideanSpace ℂ (A × D)) :
    traceRight (pureDensity φ) = resh φ * (resh φ)ᴴ := by
  ext a a'; simp [traceRight, pureDensity, resh, Matrix.mul_apply]

lemma resh_act {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] (X : Matrix D D ℂ)
    (φ : EuclideanSpace ℂ (A × D)) :
    resh (act (Matrix.kronecker (1 : Matrix A A ℂ) X) φ) = resh φ * Xᵀ := by
  ext a d
  simp [resh, act, Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply, mul_comm]

lemma resh_smul {A D : Type*} (c : ℝ) (φ : EuclideanSpace ℂ (A × D)) :
    resh (c • φ) = (c : ℂ) • resh φ := by
  ext a d; simp [resh, Complex.real_smul]

lemma tr_pd_psd {A D : Type*} [Fintype A] [Fintype D] (φ : EuclideanSpace ℂ (A × D)) :
    (traceRight (pureDensity φ)).PosSemidef := by
  rw [tr_pd]; exact Matrix.posSemidef_self_mul_conjTranspose _

lemma tr_pd_trace {A D : Type*} [Fintype A] [Fintype D] (φ : EuclideanSpace ℂ (A × D)) :
    (traceRight (pureDensity φ)).trace.re = ‖φ‖ ^ 2 := by
  rw [tr_pd, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, resh,
    Matrix.of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma tr_pd_smul {A D : Type*} [Fintype D] (c : ℝ) (φ : EuclideanSpace ℂ (A × D)) :
    traceRight (pureDensity (c • φ)) = ((c ^ 2 : ℝ) : ℂ) • traceRight (pureDensity φ) := by
  rw [tr_pd, tr_pd, resh_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  congr 1; simp [Complex.star_def, sq]

lemma sum_tr {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] {n : ℕ}
    (X : Fin n → Matrix D D ℂ) (hX : ∑ k, (X k)ᴴ * X k = 1) (φ : EuclideanSpace ℂ (A × D)) :
    ∑ k, traceRight (pureDensity (act (Matrix.kronecker (1 : Matrix A A ℂ) (X k)) φ)) =
      traceRight (pureDensity φ) := by
  simp only [tr_pd, resh_act]
  have : ∀ k, resh φ * (X k)ᵀ * (resh φ * (X k)ᵀ)ᴴ =
      resh φ * ((X k)ᴴ * X k)ᵀ * (resh φ)ᴴ := by
    intro k
    rw [Matrix.conjTranspose_mul, Matrix.transpose_mul,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
    simp only [Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, hX, Matrix.transpose_one,
    Matrix.mul_one]

lemma kraus_kron_left {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {n : ℕ} (K : Fin n → Matrix B B ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, (Matrix.kronecker (K k) (1 : Matrix C C ℂ))ᴴ * Matrix.kronecker (K k) 1 = 1 := by
  have e : ∀ k, (Matrix.kronecker (K k) (1 : Matrix C C ℂ))ᴴ * Matrix.kronecker (K k) 1 =
      Matrix.kronecker ((K k)ᴴ * K k) (1 : Matrix C C ℂ) := by
    intro k
    change (Matrix.kroneckerMap (· * ·) (K k) (1 : Matrix C C ℂ))ᴴ *
      Matrix.kroneckerMap (· * ·) (K k) 1 = Matrix.kroneckerMap (· * ·) ((K k)ᴴ * K k) 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; simp
  simp only [e]
  change ∑ k, Matrix.kroneckerMap (· * ·) ((K k)ᴴ * K k) (1 : Matrix C C ℂ) = 1
  have : ∑ k, Matrix.kroneckerMap (· * ·) ((K k)ᴴ * K k) (1 : Matrix C C ℂ) =
      Matrix.kroneckerMap (· * ·) (∑ k, (K k)ᴴ * K k) (1 : Matrix C C ℂ) := by
    ext i j; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [this, hK]; exact Matrix.one_kronecker_one

lemma kraus_kron_right {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    {n : ℕ} (K : Fin n → Matrix C C ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, (Matrix.kronecker (1 : Matrix B B ℂ) (K k))ᴴ * Matrix.kronecker 1 (K k) = 1 := by
  have e : ∀ k, (Matrix.kronecker (1 : Matrix B B ℂ) (K k))ᴴ * Matrix.kronecker 1 (K k) =
      Matrix.kronecker (1 : Matrix B B ℂ) ((K k)ᴴ * K k) := by
    intro k
    change (Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) (K k))ᴴ *
      Matrix.kroneckerMap (· * ·) 1 (K k) = Matrix.kroneckerMap (· * ·) 1 ((K k)ᴴ * K k)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; simp
  simp only [e]
  change ∑ k, Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) ((K k)ᴴ * K k) = 1
  have : ∑ k, Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) ((K k)ᴴ * K k) =
      Matrix.kroneckerMap (· * ·) (1 : Matrix B B ℂ) (∑ k, (K k)ᴴ * K k) := by
    ext i j; simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [this, hK]; exact Matrix.one_kronecker_one

end LRRes

namespace LRRes
open LREnt

lemma clause2 {A D : Type*} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (ψ : EuclideanSpace ℂ (A × D)) (hψ : ‖ψ‖ = 1) {n : ℕ} (X : Fin n → Matrix D D ℂ)
    (hX : ∑ k, (X k)ᴴ * X k = 1) :
    ∑ k, ENNReal.ofReal (‖act (Matrix.kronecker (1 : Matrix A A ℂ) (X k)) ψ‖ ^ 2) *
      ENNReal.ofReal (entropy (traceRight (pureDensity
        ((‖act (Matrix.kronecker (1 : Matrix A A ℂ) (X k)) ψ‖⁻¹ : ℝ) •
          act (Matrix.kronecker (1 : Matrix A A ℂ) (X k)) ψ)))) ≤
      ENNReal.ofReal (entropy (traceRight (pureDensity ψ))) := by
  set φ : Fin n → EuclideanSpace ℂ (A × D) :=
    fun k => act (Matrix.kronecker (1 : Matrix A A ℂ) (X k)) ψ with hφ
  set p : Fin n → ℝ := fun k => ‖φ k‖ ^ 2 with hp
  set R : Fin n → Matrix A A ℂ := fun k => traceRight (pureDensity (φ k)) with hR
  have hsum : ∑ k, R k = traceRight (pureDensity ψ) := sum_tr X hX ψ
  have hp0 : ∀ k, 0 ≤ p k := fun k => sq_nonneg _
  have hp1 : ∑ k, p k = 1 := by
    have := congrArg (fun M => (Matrix.trace M).re) hsum
    simp only [Matrix.trace_sum, Complex.re_sum, hR, tr_pd_trace, hψ] at this
    simpa using this
  set ρ' : Fin n → Matrix A A ℂ := fun k => (((p k)⁻¹ : ℝ) : ℂ) • R k with hρ'
  have hnorm : ∀ k, traceRight (pureDensity ((‖φ k‖⁻¹ : ℝ) • φ k)) = ρ' k := by
    intro k; rw [tr_pd_smul, inv_pow]
  have hpsd : ∀ k, (ρ' k).PosSemidef := fun k =>
    (tr_pd_psd (φ k)).smul (by exact_mod_cast inv_nonneg.mpr (hp0 k))
  have hR0 : ∀ k, p k = 0 → R k = 0 := by
    intro k hk
    have : φ k = 0 := by
      have : ‖φ k‖ = 0 := by
        have := hk; simp only [hp] at this; exact pow_eq_zero_iff (by norm_num) |>.mp this
      exact norm_eq_zero.mp this
    simp only [hR, this]
    ext a b; simp [traceRight, pureDensity]
  have hmix : ∑ k, (p k : ℂ) • ρ' k = traceRight (pureDensity ψ) := by
    rw [← hsum]; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : p k = 0
    · rw [hR0 k hk]; simp [hk]
    · simp only [hρ', smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hk, Complex.ofReal_one, one_smul]
  have hent0 : ∀ k, 0 ≤ entropy (ρ' k) := by
    intro k
    refine entropy_nonneg _ (hpsd k) ?_
    simp only [hρ', Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hR, tr_pd_trace]
    by_cases hk : p k = 0
    · rw [hk]; simp
    · rw [inv_mul_cancel₀ hk]
  show ∑ k, ENNReal.ofReal (p k) *
      ENNReal.ofReal (entropy (traceRight (pureDensity ((‖φ k‖⁻¹ : ℝ) • φ k)))) ≤ _
  simp only [hnorm]
  calc ∑ k, ENNReal.ofReal (p k) * ENNReal.ofReal (entropy (ρ' k))
      = ENNReal.ofReal (∑ k, p k * entropy (ρ' k)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hp0 k) (hent0 k)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_mul (hp0 k)]
    _ ≤ ENNReal.ofReal (entropy (traceRight (pureDensity ψ))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← hmix]; exact concave_entropy p hp0 hp1 ρ' hpsd

end LRRes

open LindenReversibility LRRes in
theorem solution {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (ψ : EuclideanSpace ℂ (A × (B × C))) (hψ : ‖ψ‖ = 1) :
    (∀ (n : ℕ) (K : Fin n → Matrix B B ℂ), IsKrausFamily K →
      ∑ k, traceRight (pureDensity (act (liftB (K k)) ψ)) = traceRight (pureDensity ψ)) ∧
    (∀ (n : ℕ) (K : Fin n → Matrix B B ℂ), IsKrausFamily K →
      ∑ k, ENNReal.ofReal (‖act (liftB (K k)) ψ‖ ^ 2) *
          entA ((‖act (liftB (K k)) ψ‖⁻¹ : ℝ) • act (liftB (K k)) ψ) ≤ entA ψ) ∧
    (∀ (n : ℕ) (K : Fin n → Matrix C C ℂ), IsKrausFamily K →
      ∑ k, traceRight (pureDensity (act (liftC (K k)) ψ)) = traceRight (pureDensity ψ)) ∧
    (∀ (n : ℕ) (K : Fin n → Matrix C C ℂ), IsKrausFamily K →
      ∑ k, ENNReal.ofReal (‖act (liftC (K k)) ψ‖ ^ 2) *
          entA ((‖act (liftC (K k)) ψ‖⁻¹ : ℝ) • act (liftC (K k)) ψ) ≤ entA ψ) := by
  refine ⟨fun n K hK => ?_, fun n K hK => ?_, fun n K hK => ?_, fun n K hK => ?_⟩
  · exact sum_tr _ (kraus_kron_left K hK) ψ
  · exact clause2 ψ hψ _ (kraus_kron_left K hK)
  · exact sum_tr _ (kraus_kron_right K hK) ψ
  · exact clause2 ψ hψ _ (kraus_kron_right K hK)
