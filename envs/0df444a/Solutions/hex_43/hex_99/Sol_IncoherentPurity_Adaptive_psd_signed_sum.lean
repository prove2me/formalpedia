-- Prove2me | solution 1 for IncoherentPurity.Adaptive.psd_signed_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:57:28.666992+00:00
-- url     : https://prove2.me/submissions/edf2acb3-8882-40e7-926d-9378af49a709

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

section
open scoped MatrixOrder
lemma aux_pss_factor {d : ℕ} (A : Op d) (hA : A.PosSemidef) : ∃ B : Op d, A = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨B, hB⟩
end

variable {d : ℕ}

lemma aux_pss_norm_eq (A : Op d) : ‖A‖ = Real.sqrt (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2) := by
  rw [frobenius_norm_def, Real.sqrt_eq_rpow,
    Fintype.sum_prod_type' (f := fun i j => ‖A i j‖ ^ 2)]
  simp_rw [Real.rpow_two]

lemma aux_pss_sq (A : Op d) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [aux_pss_norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type' (f := fun i j => ‖A i j‖ ^ 2)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma aux_pss_cs (X Y : Op d) : (Xᴴ * Y).trace.re ≤ ‖X‖ * ‖Y‖ := by
  rw [aux_pss_norm_eq, aux_pss_norm_eq]
  have h1 : (Xᴴ * Y).trace.re = ∑ p : Fin d × Fin d, (star (X p.1 p.2) * Y p.1 p.2).re := by
    rw [Fintype.sum_prod_type' (f := fun i j => (star (X i j) * Y i j).re)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
  rw [h1]
  calc ∑ p : Fin d × Fin d, (star (X p.1 p.2) * Y p.1 p.2).re
      ≤ ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma aux_pss_abs_cs (X Y : Op d) : |(Xᴴ * Y).trace.re| ≤ ‖X‖ * ‖Y‖ := by
  rw [abs_le]
  refine ⟨?_, aux_pss_cs X Y⟩
  have := aux_pss_cs (-X) Y
  rw [conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, norm_neg] at this
  linarith

lemma aux_pss_tr_nonneg (X Y : Op d) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨B, rfl⟩ := aux_pss_factor X hX
  have h : (Bᴴ * B * Y).trace = (B * Y * Bᴴ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h]
  exact (Complex.nonneg_iff.mp (hY.mul_mul_conjTranspose_same B).trace_nonneg).1

lemma aux_pss_herm_sq (A : Op d) (hA : A.IsHermitian) : ‖A‖ ^ 2 = (A * A).trace.re := by
  rw [aux_pss_sq, hA.eq]

lemma aux_pss_mono (A D : Op d) (hA : A.PosSemidef) (hD : D.PosSemidef) : ‖A‖ ≤ ‖A + D‖ := by
  have h1 := aux_pss_herm_sq A hA.isHermitian
  have h2 := aux_pss_herm_sq (A + D) (hA.add hD).isHermitian
  have e : ((A + D) * (A + D)).trace.re = (A * A).trace.re + (A * D).trace.re +
      (D * A).trace.re + (D * D).trace.re := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
  have := aux_pss_tr_nonneg A D hA hD
  have := aux_pss_tr_nonneg D A hD hA
  have := aux_pss_tr_nonneg D D hD hD
  have hsq : ‖A‖ ^ 2 ≤ ‖A + D‖ ^ 2 := by rw [h1, h2, e]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

lemma aux_pss_diff (X Y : Op d) (hX : X.PosSemidef) (hY : Y.PosSemidef) : ‖X - Y‖ ≤ ‖X + Y‖ := by
  have hXY : (X - Y).IsHermitian := hX.isHermitian.sub hY.isHermitian
  have h1 := aux_pss_herm_sq (X - Y) hXY
  have h2 := aux_pss_herm_sq (X + Y) (hX.add hY).isHermitian
  have e1 : ((X - Y) * (X - Y)).trace.re = (X * X).trace.re - (X * Y).trace.re -
      (Y * X).trace.re + (Y * Y).trace.re := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]; ring
  have e2 : ((X + Y) * (X + Y)).trace.re = (X * X).trace.re + (X * Y).trace.re +
      (Y * X).trace.re + (Y * Y).trace.re := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
  have := aux_pss_tr_nonneg X Y hX hY
  have := aux_pss_tr_nonneg Y X hY hX
  have hsq : ‖X - Y‖ ^ 2 ≤ ‖X + Y‖ ^ 2 := by rw [h1, h2, e1, e2]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

lemma aux_pss_one : ‖(1 : Op d)‖ = Real.sqrt d := by
  have h := aux_pss_sq (1 : Op d)
  simp only [conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin,
    Complex.natCast_re] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

lemma aux_pss_trsq (P : Op d) (hP : P.PosSemidef) : (P * P).trace.re ≤ (P.trace.re) ^ 2 := by
  obtain ⟨B, rfl⟩ := aux_pss_factor P hP
  rw [← aux_pss_herm_sq _ hP.isHermitian, ← aux_pss_sq B]
  have := frobenius_norm_mul Bᴴ B
  rw [frobenius_norm_conjTranspose] at this
  have h0 : ‖Bᴴ * B‖ ^ 2 ≤ (‖B‖ * ‖B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
  nlinarith [h0]

lemma aux_pss_wcs (M P : Op d) (hM : M.IsHermitian) (hP : P.PosSemidef) :
    ((M * P).trace.re) ^ 2 ≤ P.trace.re * (M * M * P).trace.re := by
  obtain ⟨B, rfl⟩ := aux_pss_factor P hP
  have e1 : ((Bᴴ)ᴴ * (M * Bᴴ)).trace = (M * (Bᴴ * B)).trace := by
    rw [conjTranspose_conjTranspose, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have e2 : ‖Bᴴ‖ ^ 2 = (Bᴴ * B).trace.re := by
    rw [aux_pss_sq, conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  have e3 : ‖M * Bᴴ‖ ^ 2 = (M * M * (Bᴴ * B)).trace.re := by
    rw [aux_pss_sq, conjTranspose_mul, conjTranspose_conjTranspose, hM.eq]
    have : B * M * (M * Bᴴ) = B * (M * M * Bᴴ) := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc (M * M)]
  have hcs := aux_pss_abs_cs Bᴴ (M * Bᴴ)
  rw [e1] at hcs
  rw [← e2, ← e3, ← mul_pow]
  calc ((M * (Bᴴ * B)).trace.re) ^ 2 = |(M * (Bᴴ * B)).trace.re| ^ 2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hcs 2

lemma aux_pss_pert_herm (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).IsHermitian := by
  unfold perturbation Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.conjTranspose_smul, (E.hermitian i).eq]
  simp

lemma aux_pss_pert_trace (E : Encoding d) (θ : Vec (gaussDim d)) :
    (perturbation E θ).trace = 0 := by
  unfold perturbation
  rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Matrix.trace_smul, E.traceless i, smul_zero]

lemma aux_pss_dot (E : Encoding d) (θ η : Vec (gaussDim d)) :
    (perturbation E θ * perturbation E η).trace.re = dot θ η := by
  simp only [perturbation, Finset.sum_mul_sum, smul_mul_smul, trace_sum, trace_smul,
    Complex.re_sum, Complex.smul_re, E.orthonormal]
  simp [dot, mul_ite, Finset.sum_ite_eq]

lemma aux_pss_normSq (E : Encoding d) (θ : Vec (gaussDim d)) :
    normSq θ = ‖perturbation E θ‖ ^ 2 := by
  rw [aux_pss_herm_sq _ (aux_pss_pert_herm E θ), aux_pss_dot]; rfl

lemma aux_pss_sqrt (E : Encoding d) (θ : Vec (gaussDim d)) :
    Real.sqrt (normSq θ) = ‖perturbation E θ‖ := by
  rw [aux_pss_normSq E θ, Real.sqrt_sq (norm_nonneg _)]

lemma aux_pss_pert_sum (E : Encoding d) (z : ℕ → Vec (gaussDim d)) (S : Finset ℕ) (b : ℕ → ℝ) :
    perturbation E (∑ i ∈ S, b i • z i) = ∑ i ∈ S, b i • perturbation E (z i) := by
  simp only [perturbation, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem solution {d : ℕ} (E : Encoding d) (z : ℕ → Vec (gaussDim d)) (T : Finset ℕ)
    (hz : ∀ i ∈ T, ((1 : Op d) + perturbation E (z i)).PosSemidef) :
  (∀ i ∈ T, normSq (z i) ≤ (d : ℝ) ^ 2) ∧
  ∀ S ⊆ T, ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 1) →
    Real.sqrt (normSq (∑ i ∈ S, b i • z i)) ≤
      Real.sqrt (normSq (∑ i ∈ T, z i)) + 2 * T.card * Real.sqrt d := by
  refine ⟨fun i hi => ?_, fun S hST b hb => ?_⟩
  · set M := perturbation E (z i)
    have hP := hz i hi
    have htrM : M.trace = 0 := aux_pss_pert_trace E (z i)
    have h1 := aux_pss_trsq _ hP
    have e1 : ((1 + M) * (1 + M)).trace.re = d + (M * M).trace.re := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.trace_add,
        Matrix.trace_one, htrM, Complex.add_re, Fintype.card_fin, Complex.natCast_re]
      simp
    have e2 : (1 + M).trace.re = d := by
      simp [Matrix.trace_add, htrM]
    rw [aux_pss_normSq E, aux_pss_herm_sq _ (aux_pss_pert_herm E _)]
    rw [e1, e2] at h1
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  · rw [aux_pss_sqrt E, aux_pss_sqrt E, aux_pss_pert_sum E z S b]
    have hT1 : perturbation E (∑ i ∈ T, z i) = ∑ i ∈ T, perturbation E (z i) := by
      have := aux_pss_pert_sum E z T (fun _ => 1)
      simpa using this
    rw [hT1]
    set P : ℕ → Op d := fun i => 1 + perturbation E (z i) with hPdef
    set X : Op d := ∑ i ∈ S, (max (b i) 0) • P i
    set Y : Op d := ∑ i ∈ S, (max (-b i) 0) • P i
    set β : ℝ := ∑ i ∈ S, b i
    have hPS : ∀ i ∈ S, (P i).PosSemidef := fun i hi => hz i (hST hi)
    have hX : X.PosSemidef := Matrix.posSemidef_sum _ fun i hi => (hPS i hi).smul (le_max_right _ _)
    have hY : Y.PosSemidef := Matrix.posSemidef_sum _ fun i hi => (hPS i hi).smul (le_max_right _ _)
    have hdecomp : ∑ i ∈ S, b i • perturbation E (z i) = X - Y - β • (1 : Op d) := by
      simp only [X, Y, β, Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb' : max (b i) 0 - max (-b i) 0 = b i := by
        rcases le_total 0 (b i) with h | h
        · simp [h]
        · simp [h]
      rw [← sub_smul, hb', hPdef]
      simp only [smul_add]; abel
    set a : ℕ → ℝ := fun i => if i ∈ S then |b i| else 0 with hadef
    have ha0 : ∀ i, 0 ≤ a i := fun i => by simp only [hadef]; split_ifs <;> simp
    have ha1 : ∀ i, a i ≤ 1 := fun i => by simp only [hadef]; split_ifs <;> simp [hb i]
    have hXY : X + Y = ∑ i ∈ T, a i • P i := by
      simp only [X, Y, ← Finset.sum_add_distrib, ← add_smul, hadef, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rcases le_total 0 (b i) with h | h
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_nonpos h]
    set D : Op d := ∑ i ∈ T, (1 - a i) • P i
    have hD : D.PosSemidef := Matrix.posSemidef_sum _ fun i hi =>
      (hz i hi).smul (sub_nonneg.mpr (ha1 i))
    have hZ : X + Y + D = ∑ i ∈ T, P i := by
      rw [hXY, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul]; simp
    have hZ' : ∑ i ∈ T, P i = ∑ i ∈ T, perturbation E (z i) + (T.card : ℝ) • (1 : Op d) := by
      simp only [hPdef, Finset.sum_add_distrib, Finset.sum_const, add_comm]
      rw [Nat.cast_smul_eq_nsmul]
    have h1 : ‖X - Y‖ ≤ ‖X + Y‖ := aux_pss_diff X Y hX hY
    have h2 : ‖X + Y‖ ≤ ‖∑ i ∈ T, P i‖ := by
      rw [← hZ]; exact aux_pss_mono _ _ (hX.add hY) hD
    have h3 : ‖∑ i ∈ T, P i‖ ≤ ‖∑ i ∈ T, perturbation E (z i)‖ + T.card * Real.sqrt d := by
      rw [hZ']
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, aux_pss_one, Real.norm_natCast]
    have hβ : |β| ≤ T.card := by
      calc |β| ≤ ∑ i ∈ S, |b i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hb i
        _ = S.card := by simp
        _ ≤ T.card := by exact_mod_cast Finset.card_le_card hST
    have h4 : ‖β • (1 : Op d)‖ ≤ T.card * Real.sqrt d := by
      rw [norm_smul, aux_pss_one, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hβ (Real.sqrt_nonneg _)
    rw [hdecomp]
    calc ‖X - Y - β • (1 : Op d)‖ ≤ ‖X - Y‖ + ‖β • (1 : Op d)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
