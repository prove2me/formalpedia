-- Prove2me | solution 1 for DHRUniq.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T18:34:29.184253+00:00
-- url     : https://prove2.me/submissions/cc188c55-d28e-49c2-8163-6338dc68e391

import Mathlib
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_40.hex_d4.Def_DHRUniq_IsMaxEntRep
import Definitions.hex_f9.hex_76.Def_DHRUniq_IsLQCC
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState

open Matrix Kronecker
open scoped ComplexOrder
open ObliviousRSP (pureState)
open WildeQIT (IsDensityOperator)
open DHRUniq

private lemma isUnitVec_sum_star_mul {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : IsUnitVec v) :
    ∑ x, star (v x) * v x = 1 := by
  have h1 : ∀ x : ι, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum]
  rw [hv, Complex.ofReal_one]

private lemma orthonormal_complete {H : Type} [Fintype H] [DecidableEq H] {d : ℕ}
    (hd : Fintype.card H = d) {e : Fin d → H → ℂ} (he : IsOrthonormalFamily e) :
    ∀ y₁ y₂ : H, ∑ j : Fin d, e j y₁ * star (e j y₂) = if y₁ = y₂ then 1 else 0 := by
  let eqv : H ≃ Fin d := Fintype.equivFinOfCardEq hd
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of (fun i j => e j (eqv.symm i))
  have hU : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, U]
    have hsum := eqv.symm.sum_comp (fun y => star (e i y) * e j y)
    rw [hsum, he i j]
  have hU' : U * Uᴴ = 1 := by
    have hdet : IsUnit U.det := isUnit_iff_exists_inv'.mpr ⟨Uᴴ.det, by
      rw [← Matrix.det_mul, hU, Matrix.det_one]⟩
    have hinv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdet
    have hUh : Uᴴ = U⁻¹ := by
      calc Uᴴ = Uᴴ * (U * U⁻¹) := by rw [hinv, Matrix.mul_one]
        _ = (Uᴴ * U) * U⁻¹ := by rw [Matrix.mul_assoc]
        _ = U⁻¹ := by rw [hU, Matrix.one_mul]
    rw [hUh, hinv]
  intro y₁ y₂
  have h := congr_fun (congr_fun hU' (eqv y₁)) (eqv y₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq, U] at h
  exact h

private noncomputable def fourierPhase (d : ℕ) (s m : Fin d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((s.val * m.val : ℕ) : ℂ) / (d : ℂ))

private lemma fourierPhase_star (d : ℕ) (s m : Fin d) :
    star (fourierPhase d s m) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((s.val * m.val : ℕ) : ℂ) / (d : ℂ))) := by
  unfold fourierPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private lemma fourierPhase_mul_star (d : ℕ) (s m : Fin d) :
    fourierPhase d s m * star (fourierPhase d s m) = 1 := by
  rw [fourierPhase_star, fourierPhase, ← Complex.exp_add]
  simp

private lemma fourierPhase_star_mul (d : ℕ) (s m : Fin d) :
    star (fourierPhase d s m) * fourierPhase d s m = 1 := by
  rw [mul_comm, fourierPhase_mul_star]

private lemma sum_fourierPhase_star_mul {d : ℕ} (hd : 0 < d) (m₁ m₂ : Fin d) :
    ∑ s : Fin d, star (fourierPhase d s m₁) * fourierPhase d s m₂ =
      if m₁ = m₂ then (d : ℂ) else 0 := by
  by_cases hEq : m₁ = m₂
  · subst hEq
    simp_rw [fourierPhase_star_mul]
    simp
  · rw [if_neg hEq]
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((m₂.val : ℤ) - (m₁.val : ℤ) : ℤ) : ℂ) / (d : ℂ))
    have hterm : ∀ s : Fin d, star (fourierPhase d s m₁) * fourierPhase d s m₂ = z ^ s.val := by
      intro s
      rw [fourierPhase_star, fourierPhase, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k)]
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have hmul : (((m₂.val : ℤ) - (m₁.val : ℤ) : ℤ) : ℂ) = (d : ℂ) * (n : ℂ) := by
        have := congr_arg (· * (d : ℂ)) hn
        field_simp [hd_ne, h2piI] at this
        exact this
      have hint : (m₂.val : ℤ) - (m₁.val : ℤ) = n * (d : ℤ) := by
        have h1 : (m₂.val : ℤ) - (m₁.val : ℤ) = (d : ℤ) * n := by exact_mod_cast hmul
        linarith
      have hm1 : (m₁.val : ℤ) < d := Int.ofNat_lt.mpr m₁.isLt
      have hm2 : (m₂.val : ℤ) < d := Int.ofNat_lt.mpr m₂.isLt
      have hne_diff : (m₂.val : ℤ) - (m₁.val : ℤ) ≠ 0 := by
        intro h0
        apply hEq
        exact Fin.ext (by omega)
      have hlt_abs : |(m₂.val : ℤ) - (m₁.val : ℤ)| < d := by
        rw [abs_lt]; omega
      have hge : (d : ℤ) ≤ |n * (d : ℤ)| := by
        have hn0 : n ≠ 0 := by
          intro h0; subst h0; simp at hint; exact hne_diff hint
        have hn1 : 1 ≤ |n| := Int.one_le_abs hn0
        have hd_int : (0 : ℤ) < d := Int.natCast_pos.mpr hd
        rw [abs_mul, abs_of_pos hd_int]
        nlinarith
      rw [← hint] at hge
      omega
    rw [geom_sum_eq hz_ne]
    have hzd : z ^ d = 1 := by
      rw [← Complex.exp_nat_mul]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have hexp : (d : ℂ) * (2 * Real.pi * Complex.I * (((m₂.val : ℤ) - (m₁.val : ℤ) : ℤ) : ℂ) / (d : ℂ)) =
          (((m₂.val : ℤ) - (m₁.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hd_ne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [hzd, sub_self, zero_div]

private lemma exists_LQCC_const_prod {H : Type} [Fintype H] [DecidableEq H] (d : ℕ)
    (hd : Fintype.card H = d) (ρ : Matrix (H × H) (H × H) ℂ) (hρ : IsDensityOperator ρ)
    (φA φB : H → ℂ) (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) :
    ∃ Λ₁ : Matrix (H × H) (H × H) ℂ → Matrix (H × H) (H × H) ℂ,
      IsLQCC Λ₁ ∧ Λ₁ ρ = pureState (fun z => φA z.1 * φB z.2) := by
  let eqv : Fin d ≃ H := (Fintype.equivFinOfCardEq hd).symm
  let V : Unit → Fin d → Matrix H H ℂ := fun _ i =>
    Matrix.of (fun x y => if y = eqv i then φA x else 0)
  let W : Unit × Fin d → Fin d → Matrix H H ℂ := fun _ j =>
    Matrix.of (fun x y => if y = eqv j then φB x else 0)
  have hV : ∀ h : Unit, ∑ i : Fin d, (V h i)ᴴ * V h i = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, V]
    have hterm : ∀ i : Fin d,
        ∑ x : H, star (if y₁ = eqv i then φA x else 0) * (if y₂ = eqv i then φA x else 0) =
          if y₁ = eqv i ∧ y₂ = eqv i then 1 else 0 := by
      intro i
      by_cases h1 : y₁ = eqv i <;> by_cases h2 : y₂ = eqv i
      · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul hφA
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [eqv.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
    by_cases h12 : y₁ = y₂
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  have hW : ∀ h : Unit × Fin d, ∑ j : Fin d, (W h j)ᴴ * W h j = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, W]
    have hterm : ∀ j : Fin d,
        ∑ x : H, star (if y₁ = eqv j then φB x else 0) * (if y₂ = eqv j then φB x else 0) =
          if y₁ = eqv j ∧ y₂ = eqv j then 1 else 0 := by
      intro j
      by_cases h1 : y₁ = eqv j <;> by_cases h2 : y₂ = eqv j
      · simp only [h1, h2, ↓reduceIte, and_self]; exact isUnitVec_sum_star_mul hφB
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    simp_rw [hterm]
    rw [eqv.sum_comp (fun z => if y₁ = z ∧ y₂ = z then (1 : ℂ) else 0)]
    by_cases h12 : y₁ = y₂
    · subst h12; simp
    · simp [h12, Ne.symm h12]
  let K : (Unit × Fin d) × Fin d → Matrix (H × H) (H × H) ℂ :=
    fun t => ((1 : Matrix H H ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix H H ℂ)) * (1 : Matrix (H × H) (H × H) ℂ))
  have hFam : LQCCFamily H H 1 H H ((Unit × Fin d) × Fin d) K :=
    LQCCFamily.round LQCCFamily.start d d V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin d) × Fin d, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  have hK_entry : ∀ (t : (Unit × Fin d) × Fin d) (x y : H × H),
      K t x y = if y = (eqv t.1.2, eqv t.2) then φA x.1 * φB x.2 else 0 := by
    intro t x y
    simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, V, W, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    by_cases h1 : y.1 = eqv t.1.2 <;> by_cases h2 : y.2 = eqv t.2 <;>
      simp [Prod.ext_iff, h1, h2, mul_comm]
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pureState, Matrix.vecMulVec_apply, Pi.star_apply, hK_entry]
  have hterm : ∀ t : (Unit × Fin d) × Fin d,
      ∑ z₂ : H × H,
        (∑ z₁ : H × H, (if z₁ = (eqv t.1.2, eqv t.2) then φA x.1 * φB x.2 else 0) * ρ z₁ z₂) *
          star (if z₂ = (eqv t.1.2, eqv t.2) then φA y.1 * φB y.2 else 0) =
        ρ (eqv t.1.2, eqv t.2) (eqv t.1.2, eqv t.2) *
          ((φA x.1 * φB x.2) * star (φA y.1 * φB y.2)) := by
    intro t
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hstar : ∀ z₂ : H × H,
        star (if z₂ = (eqv t.1.2, eqv t.2) then φA y.1 * φB y.2 else 0) =
          if z₂ = (eqv t.1.2, eqv t.2) then star (φA y.1 * φB y.2) else 0 := by
      intro z₂; split_ifs <;> simp
    simp_rw [hstar]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have htr : ∑ t : (Unit × Fin d) × Fin d, ρ (eqv t.1.2, eqv t.2) (eqv t.1.2, eqv t.2) = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    have h1 : ∀ i : Fin d,
        ∑ j : Fin d, ρ (eqv i, eqv j) (eqv i, eqv j) = ∑ b : H, ρ (eqv i, b) (eqv i, b) :=
      fun i => eqv.sum_comp (fun b => ρ (eqv i, b) (eqv i, b))
    simp_rw [h1]
    rw [eqv.sum_comp (fun a => ∑ b : H, ρ (a, b) (a, b))]
    have hprod : ∑ a : H, ∑ b : H, ρ (a, b) (a, b) = ∑ z : H × H, ρ z z :=
      (Fintype.sum_prod_type (fun z : H × H => ρ z z)).symm
    rw [hprod]
    simpa [Matrix.trace, Matrix.diag] using hρ.2
  rw [htr, one_mul]

private lemma spectral_decomp_density {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) :
    ∃ (lam : ι → ℝ) (ψ : ι → ι → ℂ),
      (∀ k, 0 ≤ lam k) ∧ (∑ k, lam k = 1) ∧ (∀ k, IsUnitVec (ψ k)) ∧
        ρ = ∑ k, (lam k : ℂ) • pureState (ψ k) := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  refine ⟨hH.eigenvalues, fun k x => U x k, ?_, ?_, ?_, ?_⟩
  · exact hρ.1.eigenvalues_nonneg
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at htr
    have hre := congr_arg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  · intro k
    have hU : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hkk := congr_fun (congr_fun hU k) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
    have h1 : ∀ x : ι, star (U x k) * U x k = ((‖U x k‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h1, ← Complex.ofReal_sum] at hkk
    exact_mod_cast hkk
  · have hspec : ρ = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hH.spectral_theorem
    ext x y
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureState, Matrix.vecMulVec_apply,
      Pi.star_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

private lemma exists_LQCC_from_maxEnt {H : Type} [Fintype H] [DecidableEq H] (d : ℕ)
    (hd : Fintype.card H = d) (ρ : Matrix (H × H) (H × H) ℂ) (hρ : IsDensityOperator ρ)
    (P : H × H → ℂ) (hP : IsMaxEntRep d P) :
    ∃ Λ₂ : Matrix (H × H) (H × H) ℂ → Matrix (H × H) (H × H) ℂ,
      IsLQCC Λ₂ ∧ Λ₂ (pureState P) = ρ := by
  rcases hP with ⟨hd_pos, e, f, _, he_orth, hf_orth, hP_eq⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have he_comp := orthonormal_complete hd he_orth
  have hf_comp := orthonormal_complete hd hf_orth
  rcases spectral_decomp_density hρ with ⟨lam, ψ, hlam_nn, hlam_sum, hψ_unit, hρ_eq⟩
  let g : Fin d ≃ H := (Fintype.equivFinOfCardEq hd).symm
  let Idx := (H × H) × Fin d × Fin d
  let KA := Fintype.card Idx
  let eA : Fin KA ≃ Idx := (Fintype.equivFin Idx).symm
  let V0 : (H × H) → Fin d → Fin d → Matrix H H ℂ := fun k r s =>
    Matrix.of fun x y =>
      (Real.sqrt (lam k / (d : ℝ)) : ℂ) *
        ∑ m : Fin d, fourierPhase d s m * ψ k (x, g m) * star (e (m + r) y)
  let W0 : Fin d → Fin d → Matrix H H ℂ := fun r s =>
    Matrix.of fun x y =>
      star (fourierPhase d s (g.symm x)) * star (f (g.symm x + r) y)
  let V : Unit → Fin KA → Matrix H H ℂ := fun _ idx =>
    V0 (eA idx).1 (eA idx).2.1 (eA idx).2.2
  let W : Unit × Fin KA → Fin 1 → Matrix H H ℂ := fun h _ =>
    W0 (eA h.2).2.1 (eA h.2).2.2
  have hV : ∀ h : Unit, ∑ idx : Fin KA, (V h idx)ᴴ * V h idx = 1 := by
    intro _
    ext y₁ y₂
    simp only [Matrix.sum_apply, V]
    rw [eA.sum_comp (fun t => ((V0 t.1 t.2.1 t.2.2)ᴴ * V0 t.1 t.2.1 t.2.2) y₁ y₂)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k : H × H,
        ∑ rs : Fin d × Fin d, ((V0 k rs.1 rs.2)ᴴ * V0 k rs.1 rs.2) y₁ y₂ =
          (lam k : ℂ) * (1 : Matrix H H ℂ) y₁ y₂ := by
      intro k
      rw [Fintype.sum_prod_type]
      have hterm : ∀ r s : Fin d,
          ((V0 k r s)ᴴ * V0 k r s) y₁ y₂ =
            ((lam k / (d : ℝ) : ℝ) : ℂ) *
              ∑ x : H, ∑ m₁ : Fin d, ∑ m₂ : Fin d,
                (star (fourierPhase d s m₁) * fourierPhase d s m₂) *
                  (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) := by
        intro r s
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V0, Matrix.of_apply]
        have hsq : star (Real.sqrt (lam k / (d : ℝ)) : ℂ) * (Real.sqrt (lam k / (d : ℝ)) : ℂ) =
            ((lam k / (d : ℝ) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (div_nonneg (hlam_nn k) (Nat.cast_nonneg d))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul', star_sum]
        calc
          (star (Real.sqrt (lam k / (d : ℝ)) : ℂ) *
              ∑ m₁ : Fin d, star (fourierPhase d s m₁ * ψ k (x, g m₁) * star (e (m₁ + r) y₁))) *
            ((Real.sqrt (lam k / (d : ℝ)) : ℂ) *
              ∑ m₂ : Fin d, fourierPhase d s m₂ * ψ k (x, g m₂) * star (e (m₂ + r) y₂))
            = (star (Real.sqrt (lam k / (d : ℝ)) : ℂ) * (Real.sqrt (lam k / (d : ℝ)) : ℂ)) *
              ((∑ m₁ : Fin d, star (fourierPhase d s m₁ * ψ k (x, g m₁) * star (e (m₁ + r) y₁))) *
                (∑ m₂ : Fin d, fourierPhase d s m₂ * ψ k (x, g m₂) * star (e (m₂ + r) y₂))) := by
                ring
          _ = ((lam k / (d : ℝ) : ℝ) : ℂ) *
              ∑ m₁ : Fin d, ∑ m₂ : Fin d,
                (star (fourierPhase d s m₁) * fourierPhase d s m₂) *
                  (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) := by
                rw [hsq]
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun m₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m₂ _ => ?_
                simp only [star_mul', star_star]
                ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum_s : ∀ r : Fin d,
          ∑ s : Fin d, ∑ x : H, ∑ m₁ : Fin d, ∑ m₂ : Fin d,
            (star (fourierPhase d s m₁) * fourierPhase d s m₂) *
              (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) =
            (d : ℂ) * ∑ x : H, ∑ m : Fin d,
              (star (ψ k (x, g m)) * ψ k (x, g m)) * (e (m + r) y₁ * star (e (m + r) y₂)) := by
        intro r
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_comm]
        have hinner2 : ∀ m₂ : Fin d,
            ∑ s : Fin d, (star (fourierPhase d s m₁) * fourierPhase d s m₂) *
              (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) =
            (if m₁ = m₂ then (d : ℂ) else 0) *
              (star (ψ k (x, g m₁)) * ψ k (x, g m₂) * e (m₁ + r) y₁ * star (e (m₂ + r) y₂)) := by
          intro m₂
          rw [← Finset.sum_mul, sum_fourierPhase_star_mul hd_pos]
        simp_rw [hinner2]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
      simp_rw [hsum_s]
      have hsum_r : ((lam k / (d : ℝ) : ℝ) : ℂ) * ∑ r : Fin d,
          ((d : ℂ) * ∑ x : H, ∑ m : Fin d,
            (star (ψ k (x, g m)) * ψ k (x, g m)) * (e (m + r) y₁ * star (e (m + r) y₂))) =
          (lam k : ℂ) * ∑ x : H, ∑ m : Fin d,
            (star (ψ k (x, g m)) * ψ k (x, g m)) *
              ∑ r : Fin d, e (m + r) y₁ * star (e (m + r) y₂) := by
        have hcancel : ((lam k / (d : ℝ) : ℝ) : ℂ) * (d : ℂ) = (lam k : ℂ) := by
          push_cast
          have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
          field_simp [hd0]
        rw [← Finset.mul_sum, ← mul_assoc, hcancel]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
      rw [hsum_r]
      have hshift : ∀ m : Fin d,
          ∑ r : Fin d, e (m + r) y₁ * star (e (m + r) y₂) = (1 : Matrix H H ℂ) y₁ y₂ := by
        intro m
        rw [Fintype.sum_equiv (Equiv.addLeft m) (fun r => e (m + r) y₁ * star (e (m + r) y₂))
          (fun j => e j y₁ * star (e j y₂)) (fun _ => rfl)]
        simpa [Matrix.one_apply] using he_comp y₁ y₂
      simp_rw [hshift, ← Finset.sum_mul]
      have hnorm : ∑ x : H, ∑ m : Fin d, star (ψ k (x, g m)) * ψ k (x, g m) = 1 := by
        have h1 : ∀ x : H, ∑ m : Fin d, star (ψ k (x, g m)) * ψ k (x, g m) =
            ∑ b : H, star (ψ k (x, b)) * ψ k (x, b) :=
          fun x => g.sum_comp (fun b => star (ψ k (x, b)) * ψ k (x, b))
        simp_rw [h1]
        have hprod : ∑ x : H, ∑ b : H, star (ψ k (x, b)) * ψ k (x, b) =
            ∑ z : H × H, star (ψ k z) * ψ k z :=
          (Fintype.sum_prod_type (fun z : H × H => star (ψ k z) * ψ k z)).symm
        rw [hprod]
        exact isUnitVec_sum_star_mul (hψ_unit k)
      rw [hnorm, one_mul]
    simp_rw [hinner, ← Finset.sum_mul, ← Complex.ofReal_sum, hlam_sum, Complex.ofReal_one, one_mul]
  have hW : ∀ h : Unit × Fin KA, ∑ j : Fin 1, (W h j)ᴴ * W h j = 1 := by
    intro h
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, W]
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W0, Matrix.of_apply, Matrix.one_apply]
    rw [← g.sum_comp (fun x =>
      star (star (fourierPhase d (eA h.2).2.2 (g.symm x)) * star (f (g.symm x + (eA h.2).2.1) y₁)) *
        (star (fourierPhase d (eA h.2).2.2 (g.symm x)) * star (f (g.symm x + (eA h.2).2.1) y₂)))]
    have hsimp : ∀ m : Fin d,
        star (star (fourierPhase d (eA h.2).2.2 (g.symm (g m))) *
            star (f (g.symm (g m) + (eA h.2).2.1) y₁)) *
          (star (fourierPhase d (eA h.2).2.2 (g.symm (g m))) *
            star (f (g.symm (g m) + (eA h.2).2.1) y₂)) =
        f (m + (eA h.2).2.1) y₁ * star (f (m + (eA h.2).2.1) y₂) := by
      intro m
      simp only [Equiv.symm_apply_apply, star_mul', star_star]
      have hmul := fourierPhase_mul_star d (eA h.2).2.2 m
      calc
        fourierPhase d (eA h.2).2.2 m * f (m + (eA h.2).2.1) y₁ *
            (star (fourierPhase d (eA h.2).2.2 m) * star (f (m + (eA h.2).2.1) y₂))
          = f (m + (eA h.2).2.1) y₁ *
              (fourierPhase d (eA h.2).2.2 m * star (fourierPhase d (eA h.2).2.2 m)) *
              star (f (m + (eA h.2).2.1) y₂) := by ring
        _ = f (m + (eA h.2).2.1) y₁ * star (f (m + (eA h.2).2.1) y₂) := by rw [hmul, mul_one]
    simp_rw [hsimp]
    rw [Fintype.sum_equiv (Equiv.addRight (eA h.2).2.1)
      (fun x => f (x + (eA h.2).2.1) y₁ * star (f (x + (eA h.2).2.1) y₂))
      (fun j => f j y₁ * star (f j y₂)) (fun _ => rfl)]
    exact hf_comp y₁ y₂
  let K : (Unit × Fin KA) × Fin 1 → Matrix (H × H) (H × H) ℂ :=
    fun t => ((1 : Matrix H H ℂ) ⊗ₖ W t.1 t.2) *
      ((V t.1.1 t.1.2 ⊗ₖ (1 : Matrix H H ℂ)) * (1 : Matrix (H × H) (H × H) ℂ))
  have hFam : LQCCFamily H H 1 H H ((Unit × Fin KA) × Fin 1) K :=
    LQCCFamily.round LQCCFamily.start KA 1 V W hV hW
  refine ⟨fun σ => ∑ t, K t * σ * (K t)ᴴ,
    ⟨1, (Unit × Fin KA) × Fin 1, inferInstance, K, Nat.zero_lt_one, hFam, fun _ => rfl⟩, ?_⟩
  have hK_mul_P : ∀ (idx : Fin KA) (x : H × H),
      (K (((), idx), 0) *ᵥ P) x =
        ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) * ψ (eA idx).1 x := by
    intro idx x
    set k := (eA idx).1
    set r := (eA idx).2.1
    set s := (eA idx).2.2
    have hK_entry : ∀ y : H × H,
        K (((), idx), 0) x y = V0 k r s x.1 y.1 * W0 r s x.2 y.2 := by
      intro y
      simp only [K, Matrix.mul_one, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, V, W]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
      ring
    simp only [Matrix.mulVec, dotProduct, hK_entry]
    rw [Fintype.sum_prod_type]
    have hP_rw : ∀ y₁ y₂ : H, P (y₁, y₂) =
        ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) * ∑ j : Fin d, e j y₁ * f j y₂ := by
      intro y₁ y₂
      rw [hP_eq y₁ y₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hP_rw]
    set m₂ := g.symm x.2
    have hsum_y2 : ∀ y₁ : H,
        ∑ y₂ : H, V0 k r s x.1 y₁ * W0 r s x.2 y₂ *
            (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) * ∑ j : Fin d, e j y₁ * f j y₂) =
          V0 k r s x.1 y₁ * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
            star (fourierPhase d s m₂) * e (m₂ + r) y₁ := by
      intro y₁
      have h1 : ∀ y₂ : H,
          V0 k r s x.1 y₁ * W0 r s x.2 y₂ *
              (((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) * ∑ j : Fin d, e j y₁ * f j y₂) =
            V0 k r s x.1 y₁ * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
              star (fourierPhase d s m₂) *
              ∑ j : Fin d, e j y₁ * (star (f (m₂ + r) y₂) * f j y₂) := by
        intro y₂
        simp only [W0, Matrix.of_apply, m₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      have h2 : ∀ j : Fin d,
          ∑ y₂ : H, e j y₁ * (star (f (m₂ + r) y₂) * f j y₂) =
            e j y₁ * (if m₂ + r = j then 1 else 0) := by
        intro j
        rw [← Finset.mul_sum, hf_orth (m₂ + r) j]
      simp_rw [h2]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hsum_y2]
    have hsum_y1 :
        ∑ y₁ : H, V0 k r s x.1 y₁ * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
            star (fourierPhase d s m₂) * e (m₂ + r) y₁ =
          ((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
            star (fourierPhase d s m₂) *
            ∑ m₁ : Fin d, fourierPhase d s m₁ * ψ k (x.1, g m₁) *
              ∑ y₁ : H, star (e (m₁ + r) y₁) * e (m₂ + r) y₁ := by
      have h1 : ∀ y₁ : H,
          V0 k r s x.1 y₁ * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
              star (fourierPhase d s m₂) * e (m₂ + r) y₁ =
            ((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
              star (fourierPhase d s m₂) *
              ∑ m₁ : Fin d, fourierPhase d s m₁ * ψ k (x.1, g m₁) *
                (star (e (m₁ + r) y₁) * e (m₂ + r) y₁) := by
        intro y₁
        simp only [V0, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => by rw [Finset.mul_sum]
    rw [hsum_y1]
    have horth : ∀ m₁ : Fin d,
        ∑ y₁ : H, star (e (m₁ + r) y₁) * e (m₂ + r) y₁ = if m₁ = m₂ then 1 else 0 := by
      intro m₁
      rw [he_orth (m₁ + r) (m₂ + r)]
      simp
    simp_rw [horth]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hgm2 : g m₂ = x.2 := g.apply_symm_apply x.2
    rw [hgm2]
    have hphase : star (fourierPhase d s m₂) * (fourierPhase d s m₂ * ψ k (x.1, x.2)) =
        ψ k x := by
      rw [← mul_assoc, fourierPhase_star_mul, one_mul]
    have hsqrt : ((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt (lam k) / (d : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← Real.sqrt_mul (div_nonneg (hlam_nn k) (Nat.cast_nonneg d))]
      have : lam k / (d : ℝ) * (1 / (d : ℝ)) = lam k / ((d : ℝ) ^ 2) := by ring
      rw [this, Real.sqrt_div (hlam_nn k), Real.sqrt_sq (Nat.cast_nonneg d)]
    calc
      ((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ) *
          star (fourierPhase d s m₂) * (fourierPhase d s m₂ * ψ k (x.1, x.2))
        = (((Real.sqrt (lam k / (d : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (1 / (d : ℝ)) : ℝ) : ℂ)) *
            (star (fourierPhase d s m₂) * (fourierPhase d s m₂ * ψ k (x.1, x.2))) := by ring
      _ = ((Real.sqrt (lam k) / (d : ℝ) : ℝ) : ℂ) * ψ k x := by rw [hsqrt, hphase]
  have hK_pure : ∀ idx : Fin KA,
      K (((), idx), 0) * pureState P * (K (((), idx), 0))ᴴ =
        ((lam (eA idx).1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) • pureState (ψ (eA idx).1) := by
    intro idx
    ext x y
    have hmul : (K (((), idx), 0) * pureState P * (K (((), idx), 0))ᴴ) x y =
        (K (((), idx), 0) *ᵥ P) x * star ((K (((), idx), 0) *ᵥ P) y) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState, Matrix.vecMulVec_apply,
        Pi.star_apply, Matrix.mulVec, dotProduct]
      calc ∑ j, (∑ j₁, K (((), idx), 0) x j₁ * (P j₁ * star (P j))) * star (K (((), idx), 0) y j)
        _ = ∑ j, ∑ j₁, (K (((), idx), 0) x j₁ * P j₁) * star (K (((), idx), 0) y j * P j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => by simp only [star_mul']; ring
        _ = ∑ j₁, ∑ j, (K (((), idx), 0) x j₁ * P j₁) * star (K (((), idx), 0) y j * P j) :=
              Finset.sum_comm
        _ = (∑ j₁, K (((), idx), 0) x j₁ * P j₁) * star (∑ j, K (((), idx), 0) y j * P j) := by
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hmul, hK_mul_P idx x, hK_mul_P idx y]
    simp only [Matrix.smul_apply, smul_eq_mul, pureState, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) =
        ((lam (eA idx).1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have := Real.mul_self_sqrt (hlam_nn (eA idx).1)
      field_simp
      nlinarith
    calc
      ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) * ψ (eA idx).1 x *
          (((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) * star (ψ (eA idx).1 y))
        = (((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (lam (eA idx).1) / (d : ℝ) : ℝ) : ℂ)) *
            (ψ (eA idx).1 x * star (ψ (eA idx).1 y)) := by ring
      _ = ((lam (eA idx).1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) *
            (ψ (eA idx).1 x * star (ψ (eA idx).1 y)) := by rw [hsq]
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fin.default_eq_zero]
  simp_rw [hK_pure]
  rw [eA.sum_comp (fun t => ((lam t.1 / ((d : ℝ) ^ 2) : ℝ) : ℂ) • pureState (ψ t.1))]
  rw [Fintype.sum_prod_type, hρ_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  push_cast
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  field_simp [hd0]

theorem solution {H : Type} [Fintype H] [DecidableEq H] (d : ℕ) (hd : Fintype.card H = d)
    (ρ : Matrix (H × H) (H × H) ℂ) (hρ : IsDensityOperator ρ) (φA φB : H → ℂ)
    (hφA : IsUnitVec φA) (hφB : IsUnitVec φB) (P : H × H → ℂ) (hP : IsMaxEntRep d P) :
    ∃ Λ₁ Λ₂ : Matrix (H × H) (H × H) ℂ → Matrix (H × H) (H × H) ℂ,
      IsLQCC Λ₁ ∧ IsLQCC Λ₂ ∧ Λ₁ ρ = pureState (fun z => φA z.1 * φB z.2) ∧
        Λ₂ (pureState P) = ρ := by
  rcases exists_LQCC_const_prod d hd ρ hρ φA φB hφA hφB with ⟨Λ₁, hΛ₁, h1⟩
  rcases exists_LQCC_from_maxEnt d hd ρ hρ P hP with ⟨Λ₂, hΛ₂, h2⟩
  exact ⟨Λ₁, Λ₂, hΛ₁, hΛ₂, h1, h2⟩
