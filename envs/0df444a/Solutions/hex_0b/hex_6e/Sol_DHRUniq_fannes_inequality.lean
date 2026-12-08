-- Prove2me | solution 1 for DHRUniq.fannes_inequality
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T17:52:25.245187+00:00
-- url     : https://prove2.me/submissions/cb5f9467-909b-46ac-a5e3-0fbad1b394c5

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_2d.hex_2f.Def_WildeQIT_QMemory_vonNeumann

open Matrix Filter Topology Polynomial
open scoped MatrixOrder ComplexOrder
open WildeQIT (IsDensityOperator traceNorm)
open WildeQIT.QMemory (vonNeumann)

/-! ### Part 1: Basic spectral, trace, and PSD helpers -/

private lemma unitary_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp U.2

private lemma spectral_decomp {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hA.spectral_theorem

private lemma posSemidef_eq_sqrt_conjTranspose_mul {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A = (CFC.sqrt A)ᴴ * CFC.sqrt A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]

private lemma posSemidef_diagonal_ofReal {n : Type} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i => (d i : ℂ))).PosSemidef := by
  have h : Matrix.diagonal (fun i => (d i : ℂ)) =
      (Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)))ᴴ *
        Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd i)]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ =
      (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ)ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)ᴴ) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma posSemidef_conjTranspose_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) {D : Matrix n n ℂ} (hD : D.PosSemidef) :
    ((U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ)).PosSemidef := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hD
  have h2 : (U : Matrix n n ℂ)ᴴ * D * (U : Matrix n n ℂ) =
      (CFC.sqrt D * (U : Matrix n n ℂ))ᴴ * (CFC.sqrt D * (U : Matrix n n ℂ)) := by
    conv_lhs => rw [h1]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.le_def.mpr ⟨by simpa using hr, by simp⟩

private lemma posSemidef_dotProduct_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (v : n → ℂ) :
    0 ≤ star v ⬝ᵥ (M *ᵥ v) := by
  have h := hM.2 (Finsupp.equivFunOnFinite.symm v)
  have heq : (Finsupp.equivFunOnFinite.symm v).sum
      (fun i xi => (Finsupp.equivFunOnFinite.symm v).sum fun j xj => star xi * M i j * xj) =
      star v ⬝ᵥ (M *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change star (v i) * M i j * v j = star (v i) * (M i j * v j)
    ring
  rwa [← heq]

private lemma posSemidef_of_dotProduct_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hH : M.IsHermitian) (h : ∀ v : n → ℂ, 0 ≤ star v ⬝ᵥ (M *ᵥ v)) :
    M.PosSemidef := by
  refine ⟨hH, fun x => ?_⟩
  have heq : x.sum (fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (x : n → ℂ) ⬝ᵥ (M *ᵥ (x : n → ℂ)) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact h x

private lemma posSemidef_diag_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (i : n) : 0 ≤ (M i i).re := by
  have h := hM.2 (Finsupp.single i 1)
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at h
  simp only [star_one, one_mul, mul_one] at h
  exact (Complex.le_def.mp h).1

private lemma trace_conj_unitary {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul, Matrix.one_mul]

private lemma trace_mul_posSemidef_re_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hA
  have h2 := posSemidef_eq_sqrt_conjTranspose_mul hB
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have htr : Matrix.trace (A * B) = Matrix.trace ((T * Sᴴ)ᴴ * (T * Sᴴ)) := by
    rw [h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Matrix.trace (Sᴴ * S * (Tᴴ * T))
        = Matrix.trace (Sᴴ * (S * (Tᴴ * T))) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((S * (Tᴴ * T)) * Sᴴ) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (S * Tᴴ * (T * Sᴴ)) := by simp only [Matrix.mul_assoc]
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self (T * Sᴴ)
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => posSemidef_diag_re_nonneg hpsd i

private lemma traceNorm_eq_sum_abs_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    traceNorm A = ∑ i, |hA.eigenvalues i| := by
  let U := hA.eigenvectorUnitary
  let D : Matrix n n ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let P : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hspec : A = (U : Matrix n n ℂ) * D * (U : Matrix n n ℂ)ᴴ := spectral_decomp hA
  have hP_psd : P.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal (fun i => |hA.eigenvalues i|)
      (fun i => abs_nonneg _))
  have hP_sq : P * P = Aᴴ * A := by
    rw [hA.eq, hspec]
    dsimp only [P, D]
    calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            (U : Matrix n n ℂ)ᴴ)
        = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => ((|hA.eigenvalues i| : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.mul_one,
            Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul, abs_mul_abs_self]
          · simp [Matrix.diagonal_apply_ne _ hij]
      _ = ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) *
          ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
            (U : Matrix n n ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hsqrt : CFC.sqrt (Aᴴ * A) = P := by
    have hP0 : (0 : Matrix n n ℂ) ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP_psd
    have hM0 : (0 : Matrix n n ℂ) ≤ Aᴴ * A :=
      Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A)
    exact (CFC.sqrt_eq_iff (Aᴴ * A) P hM0 hP0).mpr hP_sq
  unfold traceNorm
  rw [hsqrt, trace_conj_unitary, Matrix.trace_diagonal]
  simp

/-! ### Part 2: CFC on diagonalized Hermitian matrices via Lagrange interpolation -/

private lemma aeval_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) p =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let A : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, Complex.ofReal_add]
    rw [hp, hq, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | monomial k c =>
    have hpow : ∀ m : ℕ, A ^ m =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      intro m
      induction m with
      | zero =>
        simp [Matrix.diagonal_one, unitary_mul_conjTranspose]
      | succ m hm =>
        rw [pow_succ, hm]
        dsimp only [A]
        calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
              ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
            = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (((d i) ^ m : ℝ) : ℂ)) *
                ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
                Matrix.diagonal (fun i => (d i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j
              by_cases hij : i = j
              · subst hij; simp [pow_succ, Complex.ofReal_mul]
              · simp [hij]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    change (c : ℂ) • A ^ k = _
    rw [hpow k, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Polynomial.eval_monomial, Complex.ofReal_mul]
    · simp [hij]

private lemma cfc_eval_eq_aeval {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsSelfAdjoint A) (p : Polynomial ℝ) :
    cfc (fun x => p.eval x) A = Polynomial.aeval A p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hcontp : ContinuousOn (fun x => p.eval x) (spectrum ℝ A) := p.continuous.continuousOn
    have hcontq : ContinuousOn (fun x => q.eval x) (spectrum ℝ A) := q.continuous.continuousOn
    simp only [Polynomial.eval_add, map_add]
    rw [cfc_add (hf := hcontp) (hg := hcontq), hp, hq]
  | monomial k c =>
    have hcont : ContinuousOn (fun x : ℝ => c * x ^ k) (spectrum ℝ A) :=
      (continuous_const.mul (continuous_pow k)).continuousOn
    have h1 : (fun x : ℝ => (Polynomial.monomial k c).eval x) = fun x => c * x ^ k := by
      ext x; simp [Polynomial.eval_monomial]
    rw [h1, cfc_const_mul c (fun x : ℝ => x ^ k) A (hf := (continuous_pow k).continuousOn),
      cfc_pow_id (R := ℝ) A k, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]

private lemma cfc_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (f : ℝ → ℝ) :
    cfc f ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (f (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  let A : Matrix n n ℂ := (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hA_sa : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    dsimp only [A]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hspec : spectrum ℝ A ⊆ Set.range d := by
    intro x hx
    rw [spectrum.mem_iff] at hx
    by_contra hnot
    apply hx
    have hne : ∀ i, (x : ℂ) - (d i : ℂ) ≠ 0 := by
      intro i h0
      apply hnot
      exact ⟨i, Complex.ofReal_injective (sub_eq_zero.mp h0).symm⟩
    have halg : algebraMap ℝ (Matrix n n ℂ) x - A =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (x : ℂ) - (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have h1 : algebraMap ℝ (Matrix n n ℂ) x =
          (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (x : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
        have hdiag : Matrix.diagonal (fun _ : n => (x : ℂ)) = (x : ℂ) • (1 : Matrix n n ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose,
          Algebra.algebraMap_eq_smul_one]
        rfl
      rw [h1]
      dsimp only [A]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine isUnit_iff_exists_inv.mpr ⟨(U : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ))⁻¹) * (U : Matrix n n ℂ)ᴴ, ?_⟩
    rw [halg]
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (x : ℂ) - (d i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ))⁻¹)) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun i => ((x : ℂ) - (d i : ℂ)) * ((x : ℂ) - (d i : ℂ))⁻¹) = 1 := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hne i)]
            · simp [hij]
          rw [h1, Matrix.mul_one, unitary_mul_conjTranspose]
  -- Construct Lagrange interpolating polynomial agreeing with f on the finite set s = image d univ
  let s : Finset ℝ := Finset.univ.image d
  let p : Polynomial ℝ :=
    ∑ x ∈ s, Polynomial.C (f x) *
      ∏ y ∈ s.erase x, Polynomial.C ((x - y)⁻¹) * (Polynomial.X - Polynomial.C y)
  have hp_eq : ∀ x ∈ s, p.eval x = f x := by
    intro x hx
    dsimp only [p]
    rw [Polynomial.eval_finset_sum]
    rw [Finset.sum_eq_single x]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hprod : ∏ y ∈ s.erase x, (Polynomial.C (x - y)⁻¹ * (Polynomial.X - Polynomial.C y)).eval x = 1 := by
        refine Finset.prod_eq_one fun y hy => ?_
        have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hy).1)
        simp [inv_mul_cancel₀ hxy]
      rw [hprod, mul_one]
    · intro z hz hzx
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hx_mem : x ∈ s.erase z := Finset.mem_erase.mpr ⟨Ne.symm hzx, hx⟩
      have h0 : ∏ y ∈ s.erase z, (Polynomial.C (z - y)⁻¹ * (Polynomial.X - Polynomial.C y)).eval x = 0 :=
        Finset.prod_eq_zero hx_mem (by simp)
      rw [h0, mul_zero]
    · intro hnot; exact absurd hx hnot
  have hcongr : Set.EqOn f (fun x => p.eval x) (spectrum ℝ A) := by
    intro x hx
    obtain ⟨i, rfl⟩ := hspec hx
    exact (hp_eq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))).symm
  have hcfc : cfc f A = cfc (fun x => p.eval x) A := cfc_congr hcongr
  rw [show ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) = A from rfl,
    hcfc, cfc_eval_eq_aeval hA_sa p, aeval_conj_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp [hp_eq (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))]
  · simp [hij]

private noncomputable def natEntropy {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  -(Matrix.trace (ρ * cfc Real.log ρ)).re

private lemma natEntropy_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) :
    natEntropy ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      ∑ i, Real.negMulLog (d i) := by
  unfold natEntropy
  rw [cfc_conj_diagonal]
  have hmul : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (d i) : ℂ)) * (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i * Real.log (d i) : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (d i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (Real.log (d i) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul]
          · simp [hij]
  rw [hmul, trace_conj_unitary, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_neg_distrib, Real.negMulLog, neg_mul]

private lemma vonNeumann_eq_natEntropy_div_log_two {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    vonNeumann ρ = natEntropy ρ / Real.log 2 := by
  let U := hρ.eigenvectorUnitary
  have hspec := spectral_decomp hρ
  conv_lhs => rw [hspec]
  conv_rhs => rw [hspec]
  rw [natEntropy_conj_diagonal]
  unfold vonNeumann
  rw [cfc_conj_diagonal]
  have hmul : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.logb 2 (hρ.eigenvalues i) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((hρ.eigenvalues i * Real.logb 2 (hρ.eigenvalues i) : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
    calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (Real.logb 2 (hρ.eigenvalues i) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Complex.ofReal_mul]
          · simp [hij]
  rw [hmul, trace_conj_unitary, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_neg_distrib, Finset.sum_div,
    Real.logb, Real.negMulLog]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Part 3: Concavity of natEntropy -/

private lemma sum_negMulLog_diag_ge_natEntropy {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (U : Matrix.unitaryGroup n ℂ) :
    natEntropy ρ ≤ ∑ i, Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ * (U : Matrix n n ℂ)) i i).re := by
  let V := hρ.isHermitian.eigenvectorUnitary
  let μ := hρ.isHermitian.eigenvalues
  have hspec : ρ = (V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.isHermitian
  conv_lhs => rw [hspec]
  conv_rhs => rw [hspec]
  rw [natEntropy_conj_diagonal]
  let W : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)
  have hWW : W * Wᴴ = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) * ((V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ))
        = (U : Matrix n n ℂ)ᴴ * ((V : Matrix n n ℂ) * (V : Matrix n n ℂ)ᴴ) * (U : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) := by
          rw [unitary_mul_conjTranspose, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul U
  have hWhW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (V : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ))
        = (V : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * (V : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) := by
          rw [unitary_mul_conjTranspose, Matrix.mul_one]
      _ = 1 := unitary_conjTranspose_mul V
  have hrow : ∀ i, ∑ j, ‖W i j‖ ^ 2 = 1 := by
    intro i
    have h := congr_arg Complex.re (congr_fun (congr_fun hWW i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcol : ∀ j, ∑ i, ‖W i j‖ ^ 2 = 1 := by
    intro j
    have h := congr_arg Complex.re (congr_fun (congr_fun hWhW j) j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, conj_mul_self_eq_norm_sq, Complex.ofReal_re]
  have hdiag : ∀ i, (((U : Matrix n n ℂ)ᴴ *
      ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ) *
      (U : Matrix n n ℂ)) i i).re = ∑ j, ‖W i j‖ ^ 2 * μ j := by
    intro i
    have hmat : (U : Matrix n n ℂ)ᴴ *
        ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ) *
        (U : Matrix n n ℂ) = W * Matrix.diagonal (fun j => (μ j : ℂ)) * Wᴴ := by
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hmat, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hμ_nonneg : ∀ j, 0 ≤ μ j := fun j => hρ.eigenvalues_nonneg j
  have hstep : ∀ i, ∑ j, ‖W i j‖ ^ 2 * Real.negMulLog (μ j) ≤
      Real.negMulLog ((((U : Matrix n n ℂ)ᴴ *
        ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ) *
        (U : Matrix n n ℂ)) i i).re) := by
    intro i
    rw [hdiag i]
    exact Real.concaveOn_negMulLog.le_map_sum
      (fun j _ => sq_nonneg _) (hrow i) (fun j _ => hμ_nonneg j)
  calc ∑ j, Real.negMulLog (μ j)
      = ∑ j, (∑ i, ‖W i j‖ ^ 2) * Real.negMulLog (μ j) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hcol j, one_mul]
    _ = ∑ i, ∑ j, ‖W i j‖ ^ 2 * Real.negMulLog (μ j) := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ ∑ i, Real.negMulLog ((((U : Matrix n n ℂ)ᴴ *
          ((V : Matrix n n ℂ) * Matrix.diagonal (fun j => (μ j : ℂ)) * (V : Matrix n n ℂ)ᴴ) *
          (U : Matrix n n ℂ)) i i).re) := Finset.sum_le_sum fun i _ => hstep i

private lemma natEntropy_concave {n : Type} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ : Matrix n n ℂ} (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * natEntropy ρ₁ + (1 - p) * natEntropy ρ₂ ≤
      natEntropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) := by
  let ρ : Matrix n n ℂ := (p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂
  have hρ : ρ.PosSemidef :=
    (hρ₁.smul (ofReal_nonneg_complex hp0)).add
      (hρ₂.smul (ofReal_nonneg_complex (sub_nonneg.mpr hp1)))
  let U := hρ.isHermitian.eigenvectorUnitary
  have hspec := spectral_decomp hρ.isHermitian
  have hdiag : ∀ i, hρ.isHermitian.eigenvalues i =
      p * (((U : Matrix n n ℂ)ᴴ * ρ₁ * (U : Matrix n n ℂ)) i i).re +
      (1 - p) * (((U : Matrix n n ℂ)ᴴ * ρ₂ * (U : Matrix n n ℂ)) i i).re := by
    intro i
    have h1 : (U : Matrix n n ℂ)ᴴ * ρ * (U : Matrix n n ℂ) =
        Matrix.diagonal (fun j => (hρ.isHermitian.eigenvalues j : ℂ)) := by
      calc (U : Matrix n n ℂ)ᴴ * ρ * (U : Matrix n n ℂ)
          = (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) *
              Matrix.diagonal (fun j => (hρ.isHermitian.eigenvalues j : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
              (U : Matrix n n ℂ) := by rw [← hspec]
        _ = ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
              Matrix.diagonal (fun j => (hρ.isHermitian.eigenvalues j : ℂ)) *
              ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
    have h2 : (U : Matrix n n ℂ)ᴴ * ρ * (U : Matrix n n ℂ) =
        (p : ℂ) • ((U : Matrix n n ℂ)ᴴ * ρ₁ * (U : Matrix n n ℂ)) +
        ((1 - p : ℝ) : ℂ) • ((U : Matrix n n ℂ)ᴴ * ρ₂ * (U : Matrix n n ℂ)) := by
      dsimp only [ρ]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have h3 := congr_arg Complex.re (congr_fun (congr_fun (h1.symm.trans h2) i) i)
    simpa using h3
  have hdiag_nonneg : ∀ (M : Matrix n n ℂ), M.PosSemidef → ∀ i,
      0 ≤ (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) i i).re :=
    fun M hM i => posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary U hM) i
  have hne : natEntropy ρ = ∑ i, Real.negMulLog (hρ.isHermitian.eigenvalues i) := by
    conv_lhs => rw [hspec]
    exact natEntropy_conj_diagonal U hρ.isHermitian.eigenvalues
  change p * natEntropy ρ₁ + (1 - p) * natEntropy ρ₂ ≤ natEntropy ρ
  rw [hne]
  have hle₁ := sum_negMulLog_diag_ge_natEntropy hρ₁ U
  have hle₂ := sum_negMulLog_diag_ge_natEntropy hρ₂ U
  calc p * natEntropy ρ₁ + (1 - p) * natEntropy ρ₂
      ≤ p * ∑ i, Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ₁ * (U : Matrix n n ℂ)) i i).re +
        (1 - p) * ∑ i, Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ₂ * (U : Matrix n n ℂ)) i i).re := by
        gcongr
    _ = ∑ i, (p * Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ₁ * (U : Matrix n n ℂ)) i i).re +
        (1 - p) * Real.negMulLog (((U : Matrix n n ℂ)ᴴ * ρ₂ * (U : Matrix n n ℂ)) i i).re) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ i, Real.negMulLog (hρ.isHermitian.eigenvalues i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hdiag i]
        exact Real.concaveOn_negMulLog.2 (hdiag_nonneg ρ₁ hρ₁ i) (hdiag_nonneg ρ₂ hρ₂ i)
          hp0 (sub_nonneg.mpr hp1) (by ring)

/-! ### Part 4: Operator monotonicity of log and convex upper bound for natEntropy -/

private lemma isUnit_of_conj_unitary_pos {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hd : ∀ i, 0 < d i) :
    IsUnit ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) := by
  refine isUnit_iff_exists_inv.mpr ⟨(U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ, ?_⟩
  calc _ = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (d i : ℂ)) *
        ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
        Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun i => (d i : ℂ) * (((d i)⁻¹ : ℝ) : ℂ)) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (hd i).ne', Complex.ofReal_one]
          · simp [hij]
        rw [h1, Matrix.mul_one, unitary_mul_conjTranspose]

private lemma one_sub_conjTranspose_mul_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : (1 - M * Mᴴ).PosSemidef) :
    (1 - Mᴴ * M).PosSemidef := by
  refine posSemidef_of_dotProduct_nonneg
    (Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian) ?_
  intro v
  let w := M *ᵥ v
  have hnorm : ∀ u : n → ℂ, (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := fun u => by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_mul_self_eq_norm_sq, Complex.ofReal_re]
  have hMw : (star w ⬝ᵥ ((M * Mᴴ) *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
    have h := posSemidef_dotProduct_nonneg hM w
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h
    have hre := (Complex.le_def.mp h).1
    simp only [Complex.sub_re, Complex.zero_re] at hre
    linarith
  have hMhw : ∑ i, ‖(Mᴴ *ᵥ w) i‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
    have heq : star w ⬝ᵥ ((M * Mᴴ) *ᵥ w) = star (Mᴴ *ᵥ w) ⬝ᵥ (Mᴴ *ᵥ w) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      congr 1; ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [heq, hnorm, hnorm] at hMw
    exact hMw
  have hww : ∑ i, ‖w i‖ ^ 2 = (star v ⬝ᵥ (Mᴴ *ᵥ w)).re := by
    have heq : star w ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w) := by
      change star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w)
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [← hnorm, heq]
  have hcs : (star v ⬝ᵥ (Mᴴ *ᵥ w)).re ≤
      Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(Mᴴ *ᵥ w) i‖ ^ 2) := by
    have h1 : (star v ⬝ᵥ (Mᴴ *ᵥ w)).re ≤ ∑ i, ‖v i‖ * ‖(Mᴴ *ᵥ w) i‖ := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (star (v i) * (Mᴴ *ᵥ w) i).re
          ≤ ‖star (v i) * (Mᴴ *ᵥ w) i‖ := Complex.re_le_norm _
        _ = ‖v i‖ * ‖(Mᴴ *ᵥ w) i‖ := by rw [norm_mul, norm_star]
    exact h1.trans (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖)
      (fun i => ‖(Mᴴ *ᵥ w) i‖))
  have hsq : ∑ i, ‖w i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
    by_cases hw0 : ∑ i, ‖w i‖ ^ 2 = 0
    · rw [hw0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · have hw_pos : 0 < ∑ i, ‖w i‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw0)
      have hsqrt_pos : 0 < Real.sqrt (∑ i, ‖w i‖ ^ 2) := Real.sqrt_pos.mpr hw_pos
      have hbound : ∑ i, ‖w i‖ ^ 2 ≤
          Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
        calc ∑ i, ‖w i‖ ^ 2
            = (star v ⬝ᵥ (Mᴴ *ᵥ w)).re := hww
          _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(Mᴴ *ᵥ w) i‖ ^ 2) := hcs
          _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by gcongr
      have hsqrt_le : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
        have : Real.sqrt (∑ i, ‖w i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤
            Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
          rwa [Real.mul_self_sqrt hw_pos.le]
        exact le_of_mul_le_mul_right this hsqrt_pos
      rwa [Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsqrt_le
  have hgoal_eq : star v ⬝ᵥ ((1 - Mᴴ * M) *ᵥ v) =
      (((∑ i, ‖v i‖ ^ 2) - (∑ i, ‖w i‖ ^ 2) : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h1 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => conj_mul_self_eq_norm_sq (v i)
    have h2 : star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      have heq : star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star w ⬝ᵥ w := by
        dsimp only [w]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1; ext i
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [heq]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => conj_mul_self_eq_norm_sq (w i)
    rw [h1, h2, Complex.ofReal_sub]
  rw [hgoal_eq]
  exact ofReal_nonneg_complex (sub_nonneg.mpr hsq)

private lemma inv_sub_inv_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℂ} (hA : A.PosSemidef) (hAu : IsUnit A)
    (hC : C.PosSemidef) (hCu : IsUnit C) (hAC : (C - A).PosSemidef) :
    (A⁻¹ - C⁻¹).PosSemidef := by
  let S := CFC.sqrt C
  let T := CFC.sqrt A
  have hSH : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian.eq
  have hTH : Tᴴ = T := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSS : S * S = C := CFC.sqrt_mul_sqrt_self C (Matrix.nonneg_iff_posSemidef.mpr hC)
  have hTT : T * T = A := CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)
  have hS_unit : IsUnit S := isUnit_of_mul_isUnit_left (by rwa [hSS])
  have hT_unit : IsUnit T := isUnit_of_mul_isUnit_left (by rwa [hTT])
  have hS_det : IsUnit S.det := hS_unit.map Matrix.detMonoidHom
  have hT_det : IsUnit T.det := hT_unit.map Matrix.detMonoidHom
  have hSinvH : (S⁻¹)ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hSH]
  have hTinvH : (T⁻¹)ᴴ = T⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hTH]
  let M : Matrix n n ℂ := S⁻¹ * T
  have hMMH : (1 - M * Mᴴ).PosSemidef := by
    have heq : 1 - M * Mᴴ = (S⁻¹)ᴴ * (C - A) * S⁻¹ := by
      dsimp only [M]
      rw [Matrix.conjTranspose_mul, hTH, hSinvH, Matrix.mul_sub, Matrix.sub_mul, ← hSS, ← hTT]
      have h1 : S⁻¹ * (S * S) * S⁻¹ = 1 := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hS_det]
      rw [h1]
      simp only [Matrix.mul_assoc]
    rw [heq]
    have h1 := posSemidef_eq_sqrt_conjTranspose_mul hAC
    have h2 : (S⁻¹)ᴴ * (C - A) * S⁻¹ = (CFC.sqrt (C - A) * S⁻¹)ᴴ * (CFC.sqrt (C - A) * S⁻¹) := by
      conv_lhs => rw [h1]
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [h2]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hMHM : (1 - Mᴴ * M).PosSemidef := one_sub_conjTranspose_mul_posSemidef hMMH
  have hCinv : C⁻¹ = S⁻¹ * S⁻¹ := by
    have h : (S⁻¹ * S⁻¹) * C = 1 := by
      rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹ S S, Matrix.nonsing_inv_mul _ hS_det,
        Matrix.one_mul, Matrix.nonsing_inv_mul _ hS_det]
    exact Matrix.inv_eq_left_inv h
  have hAinv : A⁻¹ = T⁻¹ * T⁻¹ := by
    have h : (T⁻¹ * T⁻¹) * A = 1 := by
      rw [← hTT, Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹ T T, Matrix.nonsing_inv_mul _ hT_det,
        Matrix.one_mul, Matrix.nonsing_inv_mul _ hT_det]
    exact Matrix.inv_eq_left_inv h
  have hfinal : A⁻¹ - C⁻¹ = (T⁻¹)ᴴ * (1 - Mᴴ * M) * T⁻¹ := by
    dsimp only [M]
    rw [hTinvH, Matrix.conjTranspose_mul, hTH, hSinvH, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, ← hAinv]
    congr 1
    rw [hCinv]
    calc S⁻¹ * S⁻¹
        = (T⁻¹ * T) * (S⁻¹ * S⁻¹) * (T * T⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hT_det, Matrix.mul_nonsing_inv _ hT_det,
            Matrix.one_mul, Matrix.mul_one]
      _ = T⁻¹ * (T * S⁻¹ * (S⁻¹ * T)) * T⁻¹ := by simp only [Matrix.mul_assoc]
  rw [hfinal]
  have h1 := posSemidef_eq_sqrt_conjTranspose_mul hMHM
  have h2 : (T⁻¹)ᴴ * (1 - Mᴴ * M) * T⁻¹ =
      (CFC.sqrt (1 - Mᴴ * M) * T⁻¹)ᴴ * (CFC.sqrt (1 - Mᴴ * M) * T⁻¹) := by
    symm
    rw [Matrix.conjTranspose_mul]
    calc (T⁻¹)ᴴ * (CFC.sqrt (1 - Mᴴ * M))ᴴ * (CFC.sqrt (1 - Mᴴ * M) * T⁻¹)
        = (T⁻¹)ᴴ * ((CFC.sqrt (1 - Mᴴ * M))ᴴ * CFC.sqrt (1 - Mᴴ * M)) * T⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (T⁻¹)ᴴ * (1 - Mᴴ * M) * T⁻¹ := by rw [← h1]
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private lemma inv_conj_diagonal {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hd : ∀ i, 0 < d i) :
    ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ)⁻¹ =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
  refine Matrix.inv_eq_left_inv ?_
  calc ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ)
      = (U : Matrix n n ℂ) * (Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ)) *
          ((U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun i => (d i : ℂ))) * (U : Matrix n n ℂ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        have h1 : Matrix.diagonal (fun i => (((d i)⁻¹ : ℝ) : ℂ) * (d i : ℂ)) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
              inv_mul_cancel₀ (hd i).ne', Complex.ofReal_one]
          · simp [hij]
        rw [h1, Matrix.mul_one, unitary_mul_conjTranspose]

private lemma integral_inv_sub_inv (m R : ℝ) (hm : 0 < m) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (1 / (1 + t) - 1 / (m + t)) =
      Real.log m - Real.log ((m + R) / (1 + R)) := by
  let F : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (m + t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (1 / (1 + t) - 1 / (m + t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : m + t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := (hasDerivAt_id t).const_add 1
      simpa [one_div] using this.log h1
    have hd2 : HasDerivAt (fun x => Real.log (m + x)) (1 / (m + t)) t := by
      have := (hasDerivAt_id t).const_add m
      simpa [one_div] using this.log h2
    exact hd1.sub hd2
  have hint : IntervalIntegrable (fun t => 1 / (1 + t) - 1 / (m + t)) MeasureTheory.volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hR]
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
      intro t ht; linarith [ht.1]
    · refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
      intro t ht; linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [add_zero, add_zero, Real.log_one, zero_sub,
    Real.log_div (by linarith) (by linarith)]
  ring

private lemma tendsto_log_ratio (m : ℝ) (hm : 0 < m) :
    Tendsto (fun R : ℝ => Real.log ((m + R) / (1 + R))) atTop (𝓝 0) := by
  have hratio : Tendsto (fun R : ℝ => (m + R) / (1 + R)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun R : ℝ => (m / R + 1) / (1 / R + 1)) atTop (𝓝 ((0 + 1) / (0 + 1))) := by
      refine Tendsto.div ?_ ?_ (by norm_num)
      · exact (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
      · exact (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    simp only [zero_add, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [hR.ne']
  have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  simpa [Function.comp_def, Real.log_one] using hcomp

private lemma cfc_log_sub_posSemidef {n : Type} [Fintype n] [DecidableEq n]
    (UA UC : Matrix.unitaryGroup n ℂ) (a c : n → ℝ)
    (ha_pos : ∀ i, 0 < a i) (hc_pos : ∀ i, 0 < c i)
    (hAC : ((UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (UC : Matrix n n ℂ)ᴴ -
            (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ).PosSemidef) :
    (cfc Real.log ((UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (UC : Matrix n n ℂ)ᴴ) -
     cfc Real.log ((UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ)).PosSemidef := by
  let A : Matrix n n ℂ := (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ
  let C : Matrix n n ℂ := (UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (UC : Matrix n n ℂ)ᴴ
  have hlogA : cfc Real.log A =
      (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (a i) : ℂ)) * (UA : Matrix n n ℂ)ᴴ :=
    cfc_conj_diagonal UA a Real.log
  have hlogC : cfc Real.log C =
      (UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (c i) : ℂ)) * (UC : Matrix n n ℂ)ᴴ :=
    cfc_conj_diagonal UC c Real.log
  have hH_diag : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ),
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ).IsHermitian := by
    intro U d
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  refine posSemidef_of_dotProduct_nonneg (by rw [hlogC, hlogA]; exact (hH_diag UC _).sub (hH_diag UA _)) ?_
  intro v
  have hquad : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ),
      star v ⬝ᵥ (((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
        (U : Matrix n n ℂ)ᴴ) *ᵥ v) =
      ((∑ i, ‖((U : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2 * d i : ℝ) : ℂ) := by
    intro U d
    let w := (U : Matrix n n ℂ)ᴴ *ᵥ v
    have h1 : ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) *
        (U : Matrix n n ℂ)ᴴ) *ᵥ v = (U : Matrix n n ℂ) *ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ w) := by
      simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, Matrix.dotProduct_mulVec]
    have h2 : (star v ᵥ* (U : Matrix n n ℂ)) = star w := by
      ext i
      simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    rw [h2]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_right_comm, conj_mul_self_eq_norm_sq, Complex.ofReal_mul]
  change 0 ≤ star v ⬝ᵥ ((cfc Real.log C - cfc Real.log A) *ᵥ v)
  rw [Matrix.sub_mulVec, dotProduct_sub, hlogC, hlogA, hquad, hquad, ← Complex.ofReal_sub]
  refine ofReal_nonneg_complex (sub_nonneg.mpr ?_)
  let wA := fun i => ‖((UA : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2
  let wC := fun i => ‖((UC : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2
  have hsum_eq : ∑ i, wA i = ∑ i, wC i := by
    have h1 : ∀ (U : Matrix.unitaryGroup n ℂ),
        ∑ i, ‖((U : Matrix n n ℂ)ᴴ *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
      intro U
      have h := hquad U (fun _ => 1)
      have hU' : (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => ((1 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ = 1 := by
        simp [Matrix.diagonal_one, unitary_mul_conjTranspose]
      rw [hU', Matrix.one_mulVec] at h
      have hre := congr_arg Complex.re h
      simp only [Complex.ofReal_re, mul_one] at hre
      rw [← hre]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conj_mul_self_eq_norm_sq, Complex.ofReal_re]
    rw [h1 UA, h1 UC]
  have hadd_smul : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (t : ℝ),
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ + (t : ℂ) • 1 =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i + t : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    intro U d t
    have h1 : (t : ℂ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (t : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have : Matrix.diagonal (fun _ : n => (t : ℂ)) = (t : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_add]
    · simp [hij]
  have hpt : ∀ t : ℝ, 0 ≤ t →
      ∑ i, wA i * (1 / (1 + t) - 1 / (a i + t)) ≤
      ∑ i, wC i * (1 / (1 + t) - 1 / (c i + t)) := by
    intro t ht
    have hAt : A + (t : ℂ) • 1 =
        (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => ((a i + t : ℝ) : ℂ)) * (UA : Matrix n n ℂ)ᴴ :=
      hadd_smul UA a t
    have hCt : C + (t : ℂ) • 1 =
        (UC : Matrix n n ℂ) * Matrix.diagonal (fun i => ((c i + t : ℝ) : ℂ)) * (UC : Matrix n n ℂ)ᴴ :=
      hadd_smul UC c t
    have hAt_psd : (A + (t : ℂ) • 1).PosSemidef := by
      rw [hAt]; exact posSemidef_conj_unitary UA (posSemidef_diagonal_ofReal _ fun i => by linarith [ha_pos i])
    have hCt_psd : (C + (t : ℂ) • 1).PosSemidef := by
      rw [hCt]; exact posSemidef_conj_unitary UC (posSemidef_diagonal_ofReal _ fun i => by linarith [hc_pos i])
    have hAt_u : IsUnit (A + (t : ℂ) • 1) := by
      rw [hAt]; exact isUnit_of_conj_unitary_pos UA _ (fun i => by linarith [ha_pos i])
    have hCt_u : IsUnit (C + (t : ℂ) • 1) := by
      rw [hCt]; exact isUnit_of_conj_unitary_pos UC _ (fun i => by linarith [hc_pos i])
    have hsub_t : ((C + (t : ℂ) • 1) - (A + (t : ℂ) • 1)).PosSemidef := by
      simpa [A, C, add_sub_add_right_eq_sub] using hAC
    have hinv := inv_sub_inv_posSemidef hAt_psd hAt_u hCt_psd hCt_u hsub_t
    have hinv_v := posSemidef_dotProduct_nonneg hinv v
    rw [Matrix.sub_mulVec, dotProduct_sub, hAt, hCt,
      inv_conj_diagonal UA _ (fun i => by linarith [ha_pos i]),
      inv_conj_diagonal UC _ (fun i => by linarith [hc_pos i]),
      hquad UA (fun i => (a i + t)⁻¹), hquad UC (fun i => (c i + t)⁻¹),
      ← Complex.ofReal_sub] at hinv_v
    have hinv_re : ∑ i, wC i * (c i + t)⁻¹ ≤ ∑ i, wA i * (a i + t)⁻¹ := by
      have := (Complex.le_def.mp hinv_v).1
      simp only [Complex.ofReal_re, Complex.zero_re] at this
      linarith
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_eq, one_div]
    linarith
  have hR_le : ∀ R : ℝ, 0 ≤ R →
      ∑ i, wA i * (Real.log (a i) - Real.log ((a i + R) / (1 + R))) ≤
      ∑ i, wC i * (Real.log (c i) - Real.log ((c i + R) / (1 + R))) := by
    intro R hR
    have hint_side : ∀ (w d : n → ℝ), (∀ i, 0 < d i) →
        ∫ t in (0 : ℝ)..R, (∑ i, w i * (1 / (1 + t) - 1 / (d i + t))) =
          ∑ i, w i * (Real.log (d i) - Real.log ((d i + R) / (1 + R))) := by
      intro w d hd
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_const_mul, integral_inv_sub_inv (d i) R (hd i) hR]
      · intro i _
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hR]
        refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
        · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
            (fun t ht => by linarith [ht.1])
        · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
            (fun t ht => by linarith [ht.1, hd i])
    rw [← hint_side wA a ha_pos, ← hint_side wC c hc_pos]
    refine intervalIntegral.integral_mono_on hR ?_ ?_ (fun t ht => hpt t ht.1)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun t ht => by linarith [ht.1])
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun t ht => by linarith [ht.1, ha_pos i])
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun t ht => by linarith [ht.1])
      · exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
          (fun t ht => by linarith [ht.1, hc_pos i])
  have htendA : Tendsto (fun R : ℝ => ∑ i, wA i * (Real.log (a i) - Real.log ((a i + R) / (1 + R))))
      atTop (𝓝 (∑ i, wA i * Real.log (a i))) := by
    have : ∑ i, wA i * Real.log (a i) = ∑ i, wA i * (Real.log (a i) - 0) := by simp
    rw [this]
    exact tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_log_ratio (a i) (ha_pos i)))
  have htendC : Tendsto (fun R : ℝ => ∑ i, wC i * (Real.log (c i) - Real.log ((c i + R) / (1 + R))))
      atTop (𝓝 (∑ i, wC i * Real.log (c i))) := by
    have : ∑ i, wC i * Real.log (c i) = ∑ i, wC i * (Real.log (c i) - 0) := by simp
    rw [this]
    exact tendsto_finsetSum _ fun i _ =>
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_log_ratio (c i) (hc_pos i)))
  exact le_of_tendsto_of_tendsto htendA htendC
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun R hR => hR_le R hR)

private lemma trace_mul_cfc_log_le_add {n : Type} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.trace (A * cfc Real.log A)).re ≤ (Matrix.trace (A * cfc Real.log (A + B))).re := by
  let UA := hA.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  have hA_spec : A = (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ :=
    spectral_decomp hA.isHermitian
  have hAB : (A + B).PosSemidef := hA.add hB
  let UC := hAB.isHermitian.eigenvectorUnitary
  let c := hAB.isHermitian.eigenvalues
  have hAB_spec : A + B =
      (UC : Matrix n n ℂ) * Matrix.diagonal (fun i => (c i : ℂ)) * (UC : Matrix n n ℂ)ᴴ :=
    spectral_decomp hAB.isHermitian
  let α : n → ℝ := fun j => (((UC : Matrix n n ℂ)ᴴ * A * (UC : Matrix n n ℂ)) j j).re
  have hα_zero : ∀ j, c j = 0 → α j = 0 := by
    intro j hcj
    have hA_le : 0 ≤ α j := posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary UC hA) j
    have hB_le : 0 ≤ (((UC : Matrix n n ℂ)ᴴ * B * (UC : Matrix n n ℂ)) j j).re :=
      posSemidef_diag_re_nonneg (posSemidef_conjTranspose_unitary UC hB) j
    have hsum : α j + (((UC : Matrix n n ℂ)ᴴ * B * (UC : Matrix n n ℂ)) j j).re = c j := by
      have h1 : (UC : Matrix n n ℂ)ᴴ * (A + B) * (UC : Matrix n n ℂ) =
          Matrix.diagonal (fun k => (c k : ℂ)) := by
        calc (UC : Matrix n n ℂ)ᴴ * (A + B) * (UC : Matrix n n ℂ)
            = (UC : Matrix n n ℂ)ᴴ * ((UC : Matrix n n ℂ) *
                Matrix.diagonal (fun k => (c k : ℂ)) * (UC : Matrix n n ℂ)ᴴ) * (UC : Matrix n n ℂ) := by
              rw [← hAB_spec]
          _ = ((UC : Matrix n n ℂ)ᴴ * (UC : Matrix n n ℂ)) *
                Matrix.diagonal (fun k => (c k : ℂ)) * ((UC : Matrix n n ℂ)ᴴ * (UC : Matrix n n ℂ)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      have h2 := congr_arg Complex.re (congr_fun (congr_fun h1 j) j)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re,
        Matrix.diagonal_apply_eq, Complex.ofReal_re] at h2
      exact h2
    linarith
  have htr_diag : ∀ (M : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ),
      (Matrix.trace (M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)) *
        (U : Matrix n n ℂ)ᴴ))).re =
      ∑ j, (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) j j).re * d j := by
    intro M U d
    have h1 : Matrix.trace (M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)) *
        (U : Matrix n n ℂ)ᴴ)) =
        Matrix.trace (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) *
          Matrix.diagonal (fun j => (d j : ℂ))) := by
      calc Matrix.trace (M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)) * (U : Matrix n n ℂ)ᴴ))
          = Matrix.trace ((M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ)))) * (U : Matrix n n ℂ)ᴴ) := by
            rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((U : Matrix n n ℂ)ᴴ * (M * ((U : Matrix n n ℂ) * Matrix.diagonal (fun j => (d j : ℂ))))) :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((U : Matrix n n ℂ)ᴴ * M * (U : Matrix n n ℂ)) * Matrix.diagonal (fun j => (d j : ℂ))) := by
            simp only [Matrix.mul_assoc]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hadd_smul : ∀ (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (t : ℝ),
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ + (t : ℂ) • 1 =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i + t : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    intro U d t
    have h1 : (t : ℂ) • (1 : Matrix n n ℂ) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun _ : n => (t : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have : Matrix.diagonal (fun _ : n => (t : ℂ)) = (t : ℂ) • (1 : Matrix n n ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_conjTranspose]
    rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_add]
    · simp [hij]
  have hstep : ∀ ε : ℝ, 0 < ε →
      ∑ i, a i * Real.log (a i + ε) ≤ ∑ j, α j * Real.log (c j + ε) := by
    intro ε hε
    have hAε : A + (ε : ℂ) • 1 =
        (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => ((a i + ε : ℝ) : ℂ)) * (UA : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hA_spec]
      exact hadd_smul UA a ε
    have hCε : A + B + (ε : ℂ) • 1 =
        (UC : Matrix n n ℂ) * Matrix.diagonal (fun j => ((c j + ε : ℝ) : ℂ)) * (UC : Matrix n n ℂ)ᴴ := by
      conv_lhs => rw [hAB_spec]
      exact hadd_smul UC c ε
    have hsub_ε : (((UC : Matrix n n ℂ) * Matrix.diagonal (fun j => ((c j + ε : ℝ) : ℂ)) * (UC : Matrix n n ℂ)ᴴ) -
        ((UA : Matrix n n ℂ) * Matrix.diagonal (fun i => ((a i + ε : ℝ) : ℂ)) * (UA : Matrix n n ℂ)ᴴ)).PosSemidef := by
      rw [← hAε, ← hCε]
      have : (A + B + (ε : ℂ) • 1) - (A + (ε : ℂ) • 1) = B := by abel
      rwa [this]
    have hlog_psd := cfc_log_sub_posSemidef UA UC (fun i => a i + ε) (fun j => c j + ε)
      (fun i => by linarith [hA.eigenvalues_nonneg i])
      (fun j => by linarith [hAB.eigenvalues_nonneg j]) hsub_ε
    have htr_nonneg := trace_mul_posSemidef_re_nonneg hA hlog_psd
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg,
      cfc_conj_diagonal, cfc_conj_diagonal, htr_diag, htr_diag] at htr_nonneg
    have hdiagA : ∀ i, (((UA : Matrix n n ℂ)ᴴ * A * (UA : Matrix n n ℂ)) i i).re = a i := by
      intro i
      have h1 : (UA : Matrix n n ℂ)ᴴ * A * (UA : Matrix n n ℂ) = Matrix.diagonal (fun k => (a k : ℂ)) := by
        calc (UA : Matrix n n ℂ)ᴴ * A * (UA : Matrix n n ℂ)
            = (UA : Matrix n n ℂ)ᴴ * ((UA : Matrix n n ℂ) *
                Matrix.diagonal (fun k => (a k : ℂ)) * (UA : Matrix n n ℂ)ᴴ) * (UA : Matrix n n ℂ) := by
              rw [← hA_spec]
          _ = ((UA : Matrix n n ℂ)ᴴ * (UA : Matrix n n ℂ)) *
                Matrix.diagonal (fun k => (a k : ℂ)) * ((UA : Matrix n n ℂ)ᴴ * (UA : Matrix n n ℂ)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [unitary_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
      have := congr_arg Complex.re (congr_fun (congr_fun h1 i) i)
      simpa using this
    simpa only [hdiagA, α] using htr_nonneg
  have hLHS : (Matrix.trace (A * cfc Real.log A)).re = ∑ i, a i * Real.log (a i) := by
    conv_lhs => rw [hA_spec]
    rw [cfc_conj_diagonal]
    have hmul : ((UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * (UA : Matrix n n ℂ)ᴴ) *
        ((UA : Matrix n n ℂ) * Matrix.diagonal (fun i => (Real.log (a i) : ℂ)) * (UA : Matrix n n ℂ)ᴴ) =
        (UA : Matrix n n ℂ) * Matrix.diagonal (fun i => ((a i * Real.log (a i) : ℝ) : ℂ)) *
          (UA : Matrix n n ℂ)ᴴ := by
      calc _ = (UA : Matrix n n ℂ) * (Matrix.diagonal (fun i => (a i : ℂ)) *
            ((UA : Matrix n n ℂ)ᴴ * (UA : Matrix n n ℂ)) *
            Matrix.diagonal (fun i => (Real.log (a i) : ℂ))) * (UA : Matrix n n ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [unitary_conjTranspose_mul, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Complex.ofReal_mul]
            · simp [hij]
    rw [hmul, trace_conj_unitary, Matrix.trace_diagonal]
    simp
  have hRHS : (Matrix.trace (A * cfc Real.log (A + B))).re = ∑ j, α j * Real.log (c j) := by
    conv_lhs => rw [hAB_spec]
    rw [cfc_conj_diagonal, htr_diag]
  rw [hLHS, hRHS]
  have htendA : Tendsto (fun ε : ℝ => ∑ i, a i * Real.log (a i + ε)) (𝓝[>] 0)
      (𝓝 (∑ i, a i * Real.log (a i))) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hai : a i = 0
    · simp [hai]
    · have h1 : Tendsto (fun ε : ℝ => a i + ε) (𝓝[>] 0) (𝓝 (a i + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      rw [add_zero] at h1
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hai).tendsto.comp h1)
  have htendC : Tendsto (fun ε : ℝ => ∑ j, α j * Real.log (c j + ε)) (𝓝[>] 0)
      (𝓝 (∑ j, α j * Real.log (c j))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hcj : c j = 0
    · simp [hα_zero j hcj]
    · have h1 : Tendsto (fun ε : ℝ => c j + ε) (𝓝[>] 0) (𝓝 (c j + 0)) :=
        tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      rw [add_zero] at h1
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hcj).tendsto.comp h1)
  exact le_of_tendsto_of_tendsto htendA htendC (eventually_nhdsWithin_of_forall fun ε hε => hstep ε hε)

private lemma natEntropy_smul_pos {n : Type} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityOperator ρ) {p : ℝ} (hp : 0 < p) :
    natEntropy ((p : ℂ) • ρ) = p * natEntropy ρ + Real.negMulLog p := by
  let U := hρ.1.isHermitian.eigenvectorUnitary
  let d := hρ.1.isHermitian.eigenvalues
  have hspec : ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ :=
    spectral_decomp hρ.1.isHermitian
  have hsmul : (p : ℂ) • ρ =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((p * d i : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
    conv_lhs => rw [hspec]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_mul]
    · simp [hij]
  have hsum : ∑ i, d i = 1 := by
    have htr := hρ.2
    rw [hspec, trace_conj_unitary, Matrix.trace_diagonal] at htr
    have := congr_arg Complex.re htr
    simpa using this
  rw [hsmul, natEntropy_conj_diagonal]
  conv_rhs => rw [hspec]
  rw [natEntropy_conj_diagonal]
  simp only [Real.negMulLog]
  calc ∑ i, -(p * d i) * Real.log (p * d i)
      = ∑ i, (p * (-(d i) * Real.log (d i)) + (-(p) * Real.log p) * d i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hdi : d i = 0
        · simp [hdi]
        · rw [Real.log_mul hp.ne' hdi]; ring
    _ = p * ∑ i, -(d i) * Real.log (d i) + (-(p) * Real.log p) * ∑ i, d i := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = p * ∑ i, -(d i) * Real.log (d i) + -p * Real.log p := by rw [hsum, mul_one]

private lemma natEntropy_convex_upper {n : Type} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ : Matrix n n ℂ} (hρ₁ : IsDensityOperator ρ₁) (hρ₂ : IsDensityOperator ρ₂)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    natEntropy ((p : ℂ) • ρ₁ + ((1 - p : ℝ) : ℂ) • ρ₂) ≤
      p * natEntropy ρ₁ + (1 - p) * natEntropy ρ₂ + Real.negMulLog p + Real.negMulLog (1 - p) := by
  let A : Matrix n n ℂ := (p : ℂ) • ρ₁
  let B : Matrix n n ℂ := ((1 - p : ℝ) : ℂ) • ρ₂
  have hA : A.PosSemidef := hρ₁.1.smul (ofReal_nonneg_complex hp0.le)
  have hB : B.PosSemidef := hρ₂.1.smul (ofReal_nonneg_complex (sub_nonneg.mpr hp1.le))
  have h1 := trace_mul_cfc_log_le_add hA hB
  have h2 := trace_mul_cfc_log_le_add hB hA
  rw [add_comm B A] at h2
  have hsum : natEntropy (A + B) ≤ natEntropy A + natEntropy B := by
    unfold natEntropy
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    linarith
  have hEA := natEntropy_smul_pos hρ₁ hp0
  have hEB := natEntropy_smul_pos hρ₂ (sub_pos.mpr hp1)
  dsimp only [A, B] at hsum
  linarith

/-! ### Part 5: Numerical and entropy bounds for Fannes inequality -/

private lemma natEntropy_le_log_support_card {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (d : n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hsum : ∑ i, d i = 1) (S : Finset n) (hS_supp : ∀ i, i ∉ S → d i = 0)
    (hS_ne : S.Nonempty) :
    natEntropy ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ) ≤
      Real.log (S.card : ℝ) := by
  rw [natEntropy_conj_diagonal]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hsum_S : ∑ i ∈ S, d i = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hS_supp i hi)
  have hE_S : ∑ i, Real.negMulLog (d i) = ∑ i ∈ S, Real.negMulLog (d i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    rw [hS_supp i hi, Real.negMulLog_zero]
  rw [hE_S]
  have hconc := Real.concaveOn_negMulLog.le_map_sum (t := S)
    (w := fun _ => (S.card : ℝ)⁻¹) (p := d)
    (fun _ _ => inv_nonneg.mpr hS_pos.le)
    (by simp [mul_inv_cancel₀ hS_pos.ne'])
    (fun i _ => hd i)
  simp only [smul_eq_mul] at hconc
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_S, mul_one, Real.negMulLog, Real.log_inv] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hS_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hS_pos.ne', one_mul] at hmul
  have hrhs : (S.card : ℝ) * (-((S.card : ℝ)⁻¹) * -Real.log (S.card : ℝ)) = Real.log (S.card : ℝ) := by
    field_simp [hS_pos.ne']
  linarith

private lemma log_one_add_le_aux (T : ℝ) (hT : 0 ≤ T) :
    Real.log (1 + T) ≤ T - T ^ 2 / (2 * (1 + T)) := by
  let h : ℝ → ℝ := fun x => x - x ^ 2 / (2 * (1 + x)) - Real.log (1 + x)
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt h (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t => t) 1 x := hasDerivAt_id x
    have hd2 : HasDerivAt (fun t => t ^ 2 / (2 * (1 + t)))
        ((2 * x * (2 * (1 + x)) - x ^ 2 * 2) / (2 * (1 + x)) ^ 2) x := by
      have hnum : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hden : HasDerivAt (fun t => 2 * (1 + t)) 2 x := by
        simpa using ((hasDerivAt_id x).const_add 1).const_mul 2
      exact hnum.div hden (by linarith [hx.1])
    have hd3 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hx1
    have hall := (hd1.sub hd2).sub hd3
    have heq_d : 1 - (2 * x * (2 * (1 + x)) - x ^ 2 * 2) / (2 * (1 + x)) ^ 2 - 1 / (1 + x) =
        x ^ 2 / (2 * (1 + x) ^ 2) := by
      have h2x1 : 2 * (1 + x) ≠ 0 := by linarith [hx.1]
      field_simp [hx1, h2x1]
      ring
    rw [heq_d] at hall
    exact hall
  have hmono : MonotoneOn h (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      positivity
  have hge := hmono (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  rw [hh0] at hge
  dsimp only [h] at hge
  linarith

private lemma numerical_fannes_bound {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT0 : 0 < T) (hT : T ≤ 1 / 6) :
    T * Real.logb 2 ((d - 1 : ℕ) : ℝ) +
      ((1 + T) * Real.log (1 + T) - T * Real.log T) / Real.log 2 ≤
    (2 * T) * Real.logb 2 (d : ℝ) + Real.negMulLog (2 * T) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdim : 2 ≤ 2 * Real.logb 2 (d : ℝ) - Real.logb 2 ((d - 1 : ℕ) : ℝ) := by
    rw [hd1_cast, Real.logb, Real.logb, ← mul_div_assoc, ← sub_div, le_div_iff₀ hlog2_pos]
    have h4 : (4 : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 2)]
    have hlog4 : Real.log 4 + Real.log ((d : ℝ) - 1) ≤ 2 * Real.log (d : ℝ) := by
      have h1 : Real.log (4 * ((d : ℝ) - 1)) ≤ Real.log ((d : ℝ) ^ 2) :=
        Real.log_le_log (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]) h4
      rw [Real.log_mul (by norm_num) (by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]),
        Real.log_pow, Nat.cast_ofNat] at h1
      exact h1
    have h4eq : Real.log 4 = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hT_bound : ((1 + T) * Real.log (1 + T) - T * Real.log T) / Real.log 2 ≤
      2 * T + Real.negMulLog (2 * T) := by
    rw [div_le_iff₀ hlog2_pos, Real.negMulLog, Real.log_mul two_ne_zero hT0.ne']
    have h1T : (1 + T) * Real.log (1 + T) ≤ T * (1 + T / 2) := by
      have hle := log_one_add_le_aux T hT0.le
      have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ 1 + T)
      have heq : (1 + T) * (T - T ^ 2 / (2 * (1 + T))) = T * (1 + T / 2) := by
        field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
        ring
      linarith
    have h1T_num : T * (1 + T / 2) ≤ (13 / 12 : ℝ) * T := by nlinarith
    have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog3_lo : (3 / 2 : ℝ) * Real.log 2 ≤ Real.log 3 := by
      have h89 : Real.log ((2 : ℝ) ^ 3) ≤ Real.log ((3 : ℝ) ^ 2) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h89
      push_cast at h89
      linarith
    have hlogT : Real.log (1 / 6) ≥ Real.log T := Real.log_le_log hT0 hT
    have hlog6 : -Real.log T ≥ Real.log 2 + Real.log 3 := by
      have : Real.log (1 / 6 : ℝ) = -(Real.log 2 + Real.log 3) := by
        rw [one_div, Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
          Real.log_mul two_ne_zero three_ne_zero]
      linarith
    have hcoeff : 0 ≤ 2 * Real.log 2 - 1 := by linarith
    have hmain : 0 ≤ Real.log 2 - 13 / 12 + (2 * Real.log 2 - 1) * Real.log 3 := by nlinarith
    have hmulT : (13 / 12 : ℝ) * T - T * Real.log T ≤
        (2 * T + -(2 * T) * (Real.log 2 + Real.log T)) * Real.log 2 := by
      have hdiff : (2 * T + -(2 * T) * (Real.log 2 + Real.log T)) * Real.log 2 -
          ((13 / 12 : ℝ) * T - T * Real.log T) =
          T * (2 * Real.log 2 - 2 * (Real.log 2) ^ 2 - 13 / 12 + (2 * Real.log 2 - 1) * (-Real.log T)) := by
        ring
      rw [← sub_nonneg, hdiff]
      refine mul_nonneg hT0.le ?_
      have := mul_le_mul_of_nonneg_left hlog6 hcoeff
      nlinarith
    linarith
  nlinarith

/-! ### Part 6: Main theorem (Winter's coupling + rank ≤ d - 1 bound) -/

theorem solution {n : Type} [Fintype n] [DecidableEq n] (σ ρ : Matrix n n ℂ)
    (hσ : IsDensityOperator σ) (hρ : IsDensityOperator ρ) (hclose : traceNorm (σ - ρ) ≤ 1 / 3) :
    |vonNeumann σ - vonNeumann ρ| ≤
      traceNorm (σ - ρ) * Real.logb 2 (Fintype.card n) + Real.negMulLog (traceNorm (σ - ρ)) := by
  have hΔ : (σ - ρ).IsHermitian := hσ.1.isHermitian.sub hρ.1.isHermitian
  let U := hΔ.eigenvectorUnitary
  let lam := hΔ.eigenvalues
  have hΔ_spec : σ - ρ = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (lam i : ℂ)) *
      (U : Matrix n n ℂ)ᴴ := spectral_decomp hΔ
  let Δpos : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((max (lam i) 0 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  let Δneg : Matrix n n ℂ := (U : Matrix n n ℂ) *
    Matrix.diagonal (fun i => ((max (-lam i) 0 : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ
  have hΔpos_psd : Δpos.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal _ fun _ => le_max_right _ _)
  have hΔneg_psd : Δneg.PosSemidef :=
    posSemidef_conj_unitary U (posSemidef_diagonal_ofReal _ fun _ => le_max_right _ _)
  have hΔ_eq : σ - ρ = Δpos - Δneg := by
    conv_lhs => rw [hΔ_spec]
    dsimp only [Δpos, Δneg]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub]
      congr 1
      rcases le_total (lam i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]
  let T : ℝ := ∑ i, max (lam i) 0
  have hT_eq_neg : ∑ i, max (-lam i) 0 = T := by
    have htr0 : (σ - ρ).trace = 0 := by rw [Matrix.trace_sub, hσ.2, hρ.2, sub_self]
    rw [hΔ_eq, Matrix.trace_sub] at htr0
    dsimp only [Δpos, Δneg] at htr0
    rw [trace_conj_unitary, trace_conj_unitary, Matrix.trace_diagonal, Matrix.trace_diagonal] at htr0
    have hre := congr_arg Complex.re htr0
    simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have htrNorm : traceNorm (σ - ρ) = 2 * T := by
    rw [traceNorm_eq_sum_abs_eigenvalues hΔ]
    have hadd : ∑ i, |lam i| = (∑ i, max (lam i) 0) + ∑ i, max (-lam i) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total (lam i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
    rw [hadd, hT_eq_neg]
    ring
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ => le_max_right _ _
  by_cases hT0 : T = 0
  · have hlam0 : ∀ i, lam i = 0 := by
      intro i
      have hpos0 : max (lam i) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right (lam j) 0)).mp hT0 i (Finset.mem_univ i)
      have hneg0 : max (-lam i) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => le_max_right (-lam j) 0)).mp
          (hT_eq_neg.trans hT0) i (Finset.mem_univ i)
      linarith [le_max_left (lam i) 0, le_max_left (-lam i) 0]
    have hσρ : σ = ρ := by
      have h0 : σ - ρ = 0 := by
        rw [hΔ_spec]
        have : Matrix.diagonal (fun i => (lam i : ℂ)) = 0 := by
          ext i j; by_cases hij : i = j <;> simp [hij, hlam0]
        rw [this, Matrix.mul_zero, Matrix.zero_mul]
      exact sub_eq_zero.mp h0
    rw [htrNorm, hT0, hσρ, sub_self, abs_zero]
    simp [Real.negMulLog_zero]
  · have hT_pos : 0 < T := lt_of_le_of_ne hT_nonneg (Ne.symm hT0)
    have hT_le : T ≤ 1 / 6 := by linarith
    have hex_pos : ∃ i, 0 < lam i := by
      by_contra hall
      push_neg at hall
      have : T = 0 := Finset.sum_eq_zero fun i _ => max_eq_right (hall i)
      exact hT0 this
    have hex_neg : ∃ i, lam i < 0 := by
      by_contra hall
      push_neg at hall
      have : ∑ i, max (-lam i) 0 = 0 :=
        Finset.sum_eq_zero fun i _ => max_eq_right (neg_nonpos.mpr (hall i))
      exact hT0 (hT_eq_neg.symm.trans this)
    obtain ⟨i_pos, hi_pos⟩ := hex_pos
    obtain ⟨i_neg, hi_neg⟩ := hex_neg
    have hcard_ge2 : 2 ≤ Fintype.card n := by
      have hne : i_pos ≠ i_neg := fun h => by subst h; linarith
      have hsub : ({i_pos, i_neg} : Finset n) ⊆ Finset.univ := Finset.subset_univ _
      have h2 : ({i_pos, i_neg} : Finset n).card = 2 := Finset.card_pair hne
      calc 2 = ({i_pos, i_neg} : Finset n).card := h2.symm
        _ ≤ Finset.univ.card := Finset.card_le_card hsub
        _ = Fintype.card n := rfl
    let ωpos : Matrix n n ℂ := ((T⁻¹ : ℝ) : ℂ) • Δpos
    let ωneg : Matrix n n ℂ := ((T⁻¹ : ℝ) : ℂ) • Δneg
    have hωpos_eq : ωpos = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((max (lam i) 0 / T : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      dsimp only [ωpos, Δpos]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [div_eq_inv_mul, Complex.ofReal_mul]
      · simp [hij]
    have hωneg_eq : ωneg = (U : Matrix n n ℂ) *
        Matrix.diagonal (fun i => ((max (-lam i) 0 / T : ℝ) : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      dsimp only [ωneg, Δneg]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [div_eq_inv_mul, Complex.ofReal_mul]
      · simp [hij]
    have hωpos : IsDensityOperator ωpos := by
      refine ⟨hΔpos_psd.smul (ofReal_nonneg_complex (inv_nonneg.mpr hT_pos.le)), ?_⟩
      rw [hωpos_eq, trace_conj_unitary, Matrix.trace_diagonal, ← Complex.ofReal_sum,
        ← Finset.sum_div]
      change (((T / T : ℝ) : ℂ)) = 1
      rw [div_self hT_pos.ne', Complex.ofReal_one]
    have hωneg : IsDensityOperator ωneg := by
      refine ⟨hΔneg_psd.smul (ofReal_nonneg_complex (inv_nonneg.mpr hT_pos.le)), ?_⟩
      rw [hωneg_eq, trace_conj_unitary, Matrix.trace_diagonal, ← Complex.ofReal_sum,
        ← Finset.sum_div, hT_eq_neg, div_self hT_pos.ne', Complex.ofReal_one]
    have hωpos_ent_nonneg : 0 ≤ natEntropy ωpos := by
      rw [hωpos_eq, natEntropy_conj_diagonal]
      refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg ?_ ?_
      · exact div_nonneg (le_max_right _ _) hT_pos.le
      · rw [div_le_one hT_pos]
        exact Finset.single_le_sum (fun j _ => le_max_right (lam j) 0) (Finset.mem_univ i)
    have hωneg_ent_nonneg : 0 ≤ natEntropy ωneg := by
      rw [hωneg_eq, natEntropy_conj_diagonal]
      refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg ?_ ?_
      · exact div_nonneg (le_max_right _ _) hT_pos.le
      · rw [div_le_one hT_pos, ← hT_eq_neg]
        exact Finset.single_le_sum (fun j _ => le_max_right (-lam j) 0) (Finset.mem_univ i)
    have hωpos_ent_le : natEntropy ωpos ≤ Real.log ((Fintype.card n - 1 : ℕ) : ℝ) := by
      let S := Finset.univ.filter (fun i : n => 0 < lam i)
      have hS_ne : S.Nonempty := ⟨i_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩⟩
      have hS_card : S.card ≤ Fintype.card n - 1 := by
        have hnot : i_neg ∉ S := by simp [S]; linarith
        have hlt : S.card < Fintype.card n := by
          have hsub : S ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => hnot (heq ▸ Finset.mem_univ i_neg)⟩
          exact Finset.card_lt_card hsub
        omega
      rw [hωpos_eq]
      refine (natEntropy_le_log_support_card U (fun i => max (lam i) 0 / T)
        (fun i => div_nonneg (le_max_right _ _) hT_pos.le)
        (by rw [← Finset.sum_div]; exact div_self hT_pos.ne')
        S (fun i hi => by
          have : ¬(0 < lam i) := by simpa [S] using hi
          rw [max_eq_right (not_lt.mp this), zero_div]) hS_ne).trans ?_
      exact Real.log_le_log (Nat.cast_pos.mpr hS_ne.card_pos) (Nat.cast_le.mpr hS_card)
    have hωneg_ent_le : natEntropy ωneg ≤ Real.log ((Fintype.card n - 1 : ℕ) : ℝ) := by
      let S := Finset.univ.filter (fun i : n => lam i < 0)
      have hS_ne : S.Nonempty := ⟨i_neg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_neg⟩⟩
      have hS_card : S.card ≤ Fintype.card n - 1 := by
        have hnot : i_pos ∉ S := by simp [S]; linarith
        have hlt : S.card < Fintype.card n := by
          have hsub : S ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => hnot (heq ▸ Finset.mem_univ i_pos)⟩
          exact Finset.card_lt_card hsub
        omega
      rw [hωneg_eq]
      refine (natEntropy_le_log_support_card U (fun i => max (-lam i) 0 / T)
        (fun i => div_nonneg (le_max_right _ _) hT_pos.le)
        (by rw [← Finset.sum_div, hT_eq_neg]; exact div_self hT_pos.ne')
        S (fun i hi => by
          have : ¬(lam i < 0) := by simpa [S] using hi
          rw [max_eq_right (neg_nonpos.mpr (not_lt.mp this)), zero_div]) hS_ne).trans ?_
      exact Real.log_le_log (Nat.cast_pos.mpr hS_ne.card_pos) (Nat.cast_le.mpr hS_card)
    let p : ℝ := 1 / (1 + T)
    have hp0 : 0 < p := by positivity
    have hp1 : p < 1 := by
      dsimp only [p]
      rw [div_lt_one (by linarith)]
      linarith
    have h1mp : 1 - p = T / (1 + T) := by
      dsimp only [p]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]; ring
    have hcouple : (p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • ωpos =
        (p : ℂ) • σ + ((1 - p : ℝ) : ℂ) • ωneg := by
      have h1 : ((1 - p : ℝ) : ℂ) • ωpos = (p : ℂ) • Δpos := by
        dsimp only [ωpos]
        rw [smul_smul, ← Complex.ofReal_mul, h1mp]
        congr 1
        dsimp only [p]
        field_simp [hT_pos.ne', show (1 + T : ℝ) ≠ 0 by linarith]
      have h2 : ((1 - p : ℝ) : ℂ) • ωneg = (p : ℂ) • Δneg := by
        dsimp only [ωneg]
        rw [smul_smul, ← Complex.ofReal_mul, h1mp]
        congr 1
        dsimp only [p]
        field_simp [hT_pos.ne', show (1 + T : ℝ) ≠ 0 by linarith]
      rw [h1, h2, ← smul_add, ← smul_add]
      congr 1
      have hsub : (ρ + Δpos) - (σ + Δneg) = 0 := by
        calc (ρ + Δpos) - (σ + Δneg) = (Δpos - Δneg) - (σ - ρ) := by abel
          _ = 0 := sub_eq_zero.mpr hΔ_eq.symm
      exact sub_eq_zero.mp hsub
    have hbin : (1 + T) * (Real.negMulLog p + Real.negMulLog (1 - p)) =
        (1 + T) * Real.log (1 + T) - T * Real.log T := by
      rw [Real.negMulLog, Real.negMulLog, h1mp]
      dsimp only [p]
      rw [one_div, Real.log_inv, Real.log_div hT_pos.ne' (by linarith)]
      field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      ring
    have hdir1 : natEntropy ρ - natEntropy σ ≤
        T * Real.log ((Fintype.card n - 1 : ℕ) : ℝ) +
          ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
      have hlo := natEntropy_concave hρ.1 hωpos.1 hp0.le hp1.le
      have hhi := natEntropy_convex_upper hσ hωneg hp0 hp1
      rw [← hcouple] at hhi
      have hcomb : p * natEntropy ρ + (1 - p) * natEntropy ωpos ≤
          p * natEntropy σ + (1 - p) * natEntropy ωneg + Real.negMulLog p + Real.negMulLog (1 - p) :=
        hlo.trans hhi
      have hmul := mul_le_mul_of_nonneg_left hcomb (by linarith : 0 ≤ 1 + T)
      have hmul_p : (1 + T) * p = 1 := by
        dsimp only [p]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      have hmul_1mp : (1 + T) * (1 - p) = T := by
        rw [h1mp]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      have hsimp : natEntropy ρ + T * natEntropy ωpos ≤
          natEntropy σ + T * natEntropy ωneg + ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
        calc natEntropy ρ + T * natEntropy ωpos
            = (1 + T) * (p * natEntropy ρ + (1 - p) * natEntropy ωpos) := by
              rw [mul_add, ← mul_assoc, hmul_p, one_mul, ← mul_assoc, hmul_1mp]
          _ ≤ (1 + T) * (p * natEntropy σ + (1 - p) * natEntropy ωneg +
                Real.negMulLog p + Real.negMulLog (1 - p)) := hmul
          _ = natEntropy σ + T * natEntropy ωneg +
                (1 + T) * (Real.negMulLog p + Real.negMulLog (1 - p)) := by
              rw [show p * natEntropy σ + (1 - p) * natEntropy ωneg + Real.negMulLog p +
                Real.negMulLog (1 - p) =
                (p * natEntropy σ + (1 - p) * natEntropy ωneg) +
                (Real.negMulLog p + Real.negMulLog (1 - p)) by ring,
                mul_add, mul_add, ← mul_assoc, hmul_p, one_mul, ← mul_assoc, hmul_1mp]
          _ = natEntropy σ + T * natEntropy ωneg +
                ((1 + T) * Real.log (1 + T) - T * Real.log T) := by rw [hbin]
      nlinarith
    have hdir2 : natEntropy σ - natEntropy ρ ≤
        T * Real.log ((Fintype.card n - 1 : ℕ) : ℝ) +
          ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
      have hlo := natEntropy_concave hσ.1 hωneg.1 hp0.le hp1.le
      have hhi := natEntropy_convex_upper hρ hωpos hp0 hp1
      rw [hcouple] at hhi
      have hcomb : p * natEntropy σ + (1 - p) * natEntropy ωneg ≤
          p * natEntropy ρ + (1 - p) * natEntropy ωpos + Real.negMulLog p + Real.negMulLog (1 - p) :=
        hlo.trans hhi
      have hmul := mul_le_mul_of_nonneg_left hcomb (by linarith : 0 ≤ 1 + T)
      have hmul_p : (1 + T) * p = 1 := by
        dsimp only [p]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      have hmul_1mp : (1 + T) * (1 - p) = T := by
        rw [h1mp]; field_simp [show (1 + T : ℝ) ≠ 0 by linarith]
      have hsimp : natEntropy σ + T * natEntropy ωneg ≤
          natEntropy ρ + T * natEntropy ωpos + ((1 + T) * Real.log (1 + T) - T * Real.log T) := by
        calc natEntropy σ + T * natEntropy ωneg
            = (1 + T) * (p * natEntropy σ + (1 - p) * natEntropy ωneg) := by
              rw [mul_add, ← mul_assoc, hmul_p, one_mul, ← mul_assoc, hmul_1mp]
          _ ≤ (1 + T) * (p * natEntropy ρ + (1 - p) * natEntropy ωpos +
                Real.negMulLog p + Real.negMulLog (1 - p)) := hmul
          _ = natEntropy ρ + T * natEntropy ωpos +
                (1 + T) * (Real.negMulLog p + Real.negMulLog (1 - p)) := by
              rw [show p * natEntropy ρ + (1 - p) * natEntropy ωpos + Real.negMulLog p +
                Real.negMulLog (1 - p) =
                (p * natEntropy ρ + (1 - p) * natEntropy ωpos) +
                (Real.negMulLog p + Real.negMulLog (1 - p)) by ring,
                mul_add, mul_add, ← mul_assoc, hmul_p, one_mul, ← mul_assoc, hmul_1mp]
          _ = natEntropy ρ + T * natEntropy ωpos +
                ((1 + T) * Real.log (1 + T) - T * Real.log T) := by rw [hbin]
      nlinarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [vonNeumann_eq_natEntropy_div_log_two hσ.1.isHermitian,
      vonNeumann_eq_natEntropy_div_log_two hρ.1.isHermitian, ← sub_div,
      abs_div, abs_of_pos hlog2_pos, htrNorm]
    have habs : |natEntropy σ - natEntropy ρ| / Real.log 2 ≤
        T * Real.logb 2 ((Fintype.card n - 1 : ℕ) : ℝ) +
          ((1 + T) * Real.log (1 + T) - T * Real.log T) / Real.log 2 := by
      rw [Real.logb, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      rw [abs_le]
      constructor <;> linarith
    exact habs.trans (numerical_fannes_bound hcard_ge2 hT_pos hT_le)
