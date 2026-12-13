-- Prove2me | solution 1 for Suzuki2026.square_law
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:42:57.256909+00:00
-- url     : https://prove2.me/submissions/72cf6f75-dcae-4762-af4e-740d642bc378

import Mathlib
import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
open scoped ComplexOrder
open scoped Matrix
lemma scalar_ineq {k : ℕ} (s : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∑ i, s i = 1)
    (A Uq : Matrix (Fin k) (Fin k) ℂ)
    (hA : ∀ i j, ‖A i j‖^2 ≤ s i * s j) (hAh : Aᴴ = A)
    (hU : ∀ i, ∑ j, ‖Uq i j‖^2 ≤ 1) (hU' : ∀ j, ∑ i, ‖Uq i j‖^2 ≤ 1) :
    ((Uq * A).trace.re)^2 ≤ ∑ i, ∑ j, ‖A i j‖^2 * ((√(s i))⁻¹ * (√(s j))⁻¹) := by
  have hAs : ∀ i j, ‖A j i‖ = ‖A i j‖ := by
    intro i j
    have := congrFun (congrFun hAh i) j
    rw [Matrix.conjTranspose_apply] at this
    rw [← this]; simp
  have hT : |(Uq * A).trace.re| ≤ ∑ p : Fin k × Fin k, ‖Uq p.1 p.2‖ * ‖A p.1 p.2‖ := by
    rw [Fintype.sum_prod_type]
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, hAs i j]
  set r : Fin k → ℝ := fun i => √(s i) with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => Real.sqrt_nonneg _
  have hrr : ∀ i, r i * r i = s i := fun i => Real.mul_self_sqrt (hs0 i)
  have hprod : ∀ p : Fin k × Fin k, ‖Uq p.1 p.2‖ * ‖A p.1 p.2‖ =
      (‖A p.1 p.2‖ * √((r p.1)⁻¹ * (r p.2)⁻¹)) * (‖Uq p.1 p.2‖ * √(r p.1 * r p.2)) := by
    rintro ⟨i, j⟩
    simp only
    by_cases h : r i * r j = 0
    · have h2 : ‖A i j‖ = 0 := by
        have : ‖A i j‖^2 ≤ 0 := by
          refine (hA i j).trans ?_
          rw [← hrr i, ← hrr j]; nlinarith [h]
        exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))
      rw [h2]; ring
    · have h1 : √((r i)⁻¹ * (r j)⁻¹) * √(r i * r j) = 1 := by
        rw [← Real.sqrt_mul (by have := hr0 i; have := hr0 j; positivity)]
        have : (r i)⁻¹ * (r j)⁻¹ * (r i * r j) = 1 := by
          have hi : r i ≠ 0 := left_ne_zero_of_mul h
          have hj : r j ≠ 0 := right_ne_zero_of_mul h
          field_simp
        rw [this]; simp
      calc _ = ‖Uq i j‖ * ‖A i j‖ * (√((r i)⁻¹ * (r j)⁻¹) * √(r i * r j)) := by rw [h1]; ring
        _ = _ := by ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
    (fun p => ‖A p.1 p.2‖ * √((r p.1)⁻¹ * (r p.2)⁻¹))
    (fun p => ‖Uq p.1 p.2‖ * √(r p.1 * r p.2))
  have hf : ∑ p : Fin k × Fin k, (‖A p.1 p.2‖ * √((r p.1)⁻¹ * (r p.2)⁻¹))^2
      = ∑ i, ∑ j, ‖A i j‖^2 * ((√(s i))⁻¹ * (√(s j))⁻¹) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (by have := hr0 i; have := hr0 j; positivity)]
  have hg : ∑ p : Fin k × Fin k, (‖Uq p.1 p.2‖ * √(r p.1 * r p.2))^2 ≤ 1 := by
    have h1 : ∑ p : Fin k × Fin k, (‖Uq p.1 p.2‖ * √(r p.1 * r p.2))^2
        ≤ ∑ p : Fin k × Fin k, ‖Uq p.1 p.2‖^2 * ((s p.1 + s p.2)/2) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hr0 _) (hr0 _))]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      nlinarith [sq_nonneg (r p.1 - r p.2), hrr p.1, hrr p.2]
    refine h1.trans ?_
    rw [Fintype.sum_prod_type]
    have e : ∀ i j, ‖Uq i j‖^2 * ((s i + s j)/2) =
        (s i * ‖Uq i j‖^2)/2 + (s j * ‖Uq i j‖^2)/2 := by intro i j; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => s j * ‖Uq i j‖^2)]
    simp only [← Finset.mul_sum]
    have a1 : ∑ i, s i * ∑ j, ‖Uq i j‖^2 ≤ 1 := by
      calc _ ≤ ∑ i, s i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hU i) (hs0 i)
        _ = 1 := by simp [hs1]
    have a2 : ∑ j, s j * ∑ i, ‖Uq i j‖^2 ≤ 1 := by
      calc _ ≤ ∑ j, s j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hU' j) (hs0 j)
        _ = 1 := by simp [hs1]
    linarith
  have hsq : ((Uq * A).trace.re)^2 ≤ (∑ p : Fin k × Fin k, ‖Uq p.1 p.2‖ * ‖A p.1 p.2‖)^2 :=
    sq_le_sq' (by linarith [abs_le.mp hT]) (by linarith [abs_le.mp hT])
  have hnn : 0 ≤ ∑ p : Fin k × Fin k, (‖A p.1 p.2‖ * √((r p.1)⁻¹ * (r p.2)⁻¹))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ _ := hsq
    _ = (∑ p : Fin k × Fin k, (‖A p.1 p.2‖ * √((r p.1)⁻¹ * (r p.2)⁻¹)) * (‖Uq p.1 p.2‖ * √(r p.1 * r p.2)))^2 := by
        rw [Finset.sum_congr rfl fun p _ => hprod p]
    _ ≤ _ := hCS
    _ ≤ _ := by rw [← hf]; nlinarith
lemma psd_diag_re {k : ℕ} (P : Matrix (Fin k) (Fin k) ℂ) (hP : P.PosSemidef) (i : Fin k) :
    0 ≤ (P i i).re ∧ (P i i).im = 0 := by
  have := hP.diag_nonneg (i := i)
  exact ⟨(Complex.nonneg_iff.mp this).1, (Complex.nonneg_iff.mp this).2.symm⟩

lemma psd_entry {k : ℕ} (P : Matrix (Fin k) (Fin k) ℂ) (hP : P.PosSemidef) (i j : Fin k) :
    ‖P i j‖^2 ≤ (P i i).re * (P j j).re := by
  have h := (hP.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  have hji : P j i = star (P i j) := (hP.1.apply j i).symm
  rw [hji] at h
  have hi := psd_diag_re P hP i
  have hj := psd_diag_re P hP j
  have h1 := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.mul_re, hi.2, hj.2, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at h1
  have : ‖P i j‖^2 = (P i j).re * (P i j).re + (P i j).im * (P i j).im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [this]; nlinarith

lemma entry_bound {k : ℕ} (s : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i) (A : Matrix (Fin k) (Fin k) ℂ)
    (hAh : Aᴴ = A)
    (hp : (Matrix.diagonal (fun i => (s i : ℂ)) + A).PosSemidef)
    (hm : (Matrix.diagonal (fun i => (s i : ℂ)) - A).PosSemidef) (i j : Fin k) :
    ‖A i j‖^2 ≤ s i * s j := by
  have hAim : ∀ i, (A i i).im = 0 := by
    intro i
    have := congrFun (congrFun hAh i) i
    rw [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2
    linarith
  have dp : ∀ i, 0 ≤ s i + (A i i).re ∧ 0 ≤ s i - (A i i).re := by
    intro i
    have h1 := (psd_diag_re _ hp i).1
    have h2 := (psd_diag_re _ hm i).1
    simp at h1 h2
    exact ⟨by linarith, by linarith⟩
  by_cases hij : i = j
  · subst hij
    have : ‖A i i‖^2 = (A i i).re * (A i i).re := by
      rw [Complex.sq_norm, Complex.normSq_apply, hAim]; ring
    rw [this]
    nlinarith [dp i]
  · have e1 := psd_entry _ hp i j
    have e2 := psd_entry _ hm i j
    simp [Matrix.diagonal_apply_ne _ hij] at e1 e2
    set q := ‖A i j‖^2 with hq
    have hq0 : 0 ≤ q := sq_nonneg _
    have di := dp i
    have dj := dp j
    have m := mul_le_mul e1 e2 hq0 (mul_nonneg (by linarith [di.1]) (by linarith [dj.1]))
    have : (s i + (A i i).re) * (s j + (A j j).re) * ((s i - (A i i).re) * (s j - (A j j).re))
        ≤ (s i * s j)^2 := by
      have a1 : 0 ≤ (s i + (A i i).re) * (s i - (A i i).re) := mul_nonneg di.1 di.2
      have a2 : 0 ≤ (s j + (A j j).re) * (s j - (A j j).re) := mul_nonneg dj.1 dj.2
      have b1 : (s i + (A i i).re) * (s i - (A i i).re) ≤ s i ^2 := by nlinarith [sq_nonneg (A i i).re]
      have b2 : (s j + (A j j).re) * (s j - (A j j).re) ≤ s j ^2 := by nlinarith [sq_nonneg (A j j).re]
      calc _ = ((s i + (A i i).re) * (s i - (A i i).re)) * ((s j + (A j j).re) * (s j - (A j j).re)) := by ring
        _ ≤ s i ^2 * s j ^2 := mul_le_mul b1 b2 a2 (sq_nonneg _)
        _ = _ := by ring
    have h3 : q * q ≤ (s i * s j)^2 := by nlinarith
    have := mul_nonneg (hs0 i) (hs0 j)
    nlinarith
def cd {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (c : Fin k → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  W * Matrix.diagonal c * Wᴴ

lemma cd_mul {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (hW : Wᴴ * W = 1) (c c' : Fin k → ℂ) :
    cd W c * cd W c' = cd W (fun i => c i * c' i) := by
  unfold cd
  calc W * Matrix.diagonal c * Wᴴ * (W * Matrix.diagonal c' * Wᴴ)
      = W * Matrix.diagonal c * (Wᴴ * W) * Matrix.diagonal c' * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hW, Matrix.mul_one, Matrix.mul_assoc W, Matrix.diagonal_mul_diagonal]

lemma cd_conjT {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (c : Fin k → ℂ) :
    (cd W c)ᴴ = cd W (fun i => star (c i)) := by
  simp [cd, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

lemma cd_one {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (hW : W * Wᴴ = 1) :
    cd W (fun _ => 1) = 1 := by
  simp [cd, hW]

lemma cd_sub {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (c c' : Fin k → ℂ) :
    cd W c - cd W c' = cd W (fun i => c i - c' i) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]

lemma cd_trace {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (hW : Wᴴ * W = 1) (c : Fin k → ℂ) :
    (cd W c).trace = ∑ i, c i := by
  unfold cd
  rw [Matrix.trace_mul_cycle, hW, Matrix.one_mul, Matrix.trace_diagonal]

lemma cd_psd {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (c : Fin k → ℂ) (h : ∀ i, 0 ≤ c i) :
    (cd W c).PosSemidef :=
  (Matrix.posSemidef_diagonal_iff.mpr h).mul_mul_conjTranspose_same W

lemma eig_unitary {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) = 1 ∧
    (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) * (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)ᴴ = 1 := by
  constructor
  · exact Unitary.coe_star_mul_self _
  · exact Unitary.coe_mul_star_self _

lemma eig_cfc {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = cd (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
      (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) := by
  rw [hA.cfc_eq]
  simp [Matrix.IsHermitian.cfc, cd, Function.comp_def]
  rfl

lemma eig_spec {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ} (hA : A.IsHermitian) :
    A = cd (hA.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
      (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
  conv_lhs => rw [hA.spectral_theorem]
  simp [cd, Function.comp_def]
  rfl

lemma cd_conj {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (hW : Wᴴ * W = 1) (c : Fin k → ℂ) :
    Wᴴ * cd W c * W = Matrix.diagonal c := by
  unfold cd
  calc Wᴴ * (W * Matrix.diagonal c * Wᴴ) * W = (Wᴴ * W) * Matrix.diagonal c * (Wᴴ * W) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW]; simp

noncomputable def sgn (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

lemma sgn_sq (t : ℝ) : sgn t * sgn t ≤ 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_mul (t : ℝ) : sgn t * t = |t| := by
  unfold sgn
  split_ifs with h1 h2
  · rw [abs_of_pos h1]; ring
  · rw [abs_of_neg h2]; ring
  · have : t = 0 := by
      rcases lt_trichotomy t 0 with h | h | h
      · exact absurd h h2
      · exact h
      · exact absurd h h1
    subst this; simp

lemma exists_U {k : ℕ} (Δ : Matrix (Fin k) (Fin k) ℂ) (hΔ : Δ.IsHermitian) :
    ∃ U : Matrix (Fin k) (Fin k) ℂ,
      (cfc (fun t : ℝ => |t|) Δ).trace.re = (U * Δ).trace.re ∧
      (1 - U * Uᴴ).PosSemidef ∧ (1 - Uᴴ * U).PosSemidef := by
  obtain ⟨h1, h2⟩ := eig_unitary hΔ
  set W := (hΔ.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) with hW
  set ev := hΔ.eigenvalues with hev
  have hspec : Δ = cd W (fun i => ((ev i : ℝ) : ℂ)) := eig_spec hΔ
  refine ⟨cd W (fun i => ((sgn (ev i) : ℝ) : ℂ)), ?_, ?_, ?_⟩
  · have key := cd_mul W h1 (fun i => ((sgn (ev i) : ℝ) : ℂ)) (fun i => ((ev i : ℝ) : ℂ))
    rw [← hspec] at key
    rw [key, eig_cfc hΔ, cd_trace W h1, cd_trace W h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, sgn_mul]
  · rw [cd_conjT, cd_mul W h1, ← cd_one W h2, cd_sub]
    apply cd_psd
    intro i
    have hh : (1:ℂ) - ((sgn (ev i) : ℝ) : ℂ) * star ((sgn (ev i) : ℝ) : ℂ)
        = ((1 - sgn (ev i) * sgn (ev i) : ℝ) : ℂ) := by simp [Complex.star_def]
    show 0 ≤ (1:ℂ) - _
    rw [hh]; exact Complex.zero_le_real.mpr (by linarith [sgn_sq (ev i)])
  · rw [cd_conjT, cd_mul W h1, ← cd_one W h2, cd_sub]
    apply cd_psd
    intro i
    have hh : (1:ℂ) - star ((sgn (ev i) : ℝ) : ℂ) * ((sgn (ev i) : ℝ) : ℂ)
        = ((1 - sgn (ev i) * sgn (ev i) : ℝ) : ℂ) := by simp [Complex.star_def]
    show 0 ≤ (1:ℂ) - _
    rw [hh]; exact Complex.zero_le_real.mpr (by linarith [sgn_sq (ev i)])

lemma tr_conj {k : ℕ} (V X : Matrix (Fin k) (Fin k) ℂ) (hV1 : Vᴴ * V = 1) :
    (V * X * Vᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hV1, Matrix.one_mul]

lemma tr_conj' {k : ℕ} (V X : Matrix (Fin k) (Fin k) ℂ) (hV2 : V * Vᴴ = 1) :
    (Vᴴ * X * V).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, hV2, Matrix.one_mul]

lemma row_bound {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℂ) (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    (h : (1 - U * Uᴴ).PosSemidef) (i : Fin k) : ∑ j, ‖(Vᴴ * U * V) i j‖^2 ≤ 1 := by
  have h' := h.conjTranspose_mul_mul_same V
  have e : Vᴴ * (1 - U * Uᴴ) * V = 1 - (Vᴴ * U * V) * (Vᴴ * U * V)ᴴ := by
    have e2 : (Vᴴ * U * V) * (Vᴴ * U * V)ᴴ = Vᴴ * (U * Uᴴ) * V := by
      calc _ = Vᴴ * U * (V * Vᴴ) * Uᴴ * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = _ := by rw [hV2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV1]
  rw [e] at h'
  have := h'.diag_nonneg (i := i)
  have e3 : ((Vᴴ * U * V) * (Vᴴ * U * V)ᴴ) i i = ((∑ j, ‖(Vᴴ * U * V) i j‖^2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply (M := (Vᴴ * U * V)), Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Complex.mul_conj ((Vᴴ * U * V) i j)
    rw [Complex.normSq_eq_norm_sq] at this
    simpa [Complex.star_def] using this
  rw [Matrix.sub_apply, e3, Matrix.one_apply_eq] at this
  have h3 := (Complex.nonneg_iff.mp this).1
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h3
  linarith

lemma col_bound {k : ℕ} (V U : Matrix (Fin k) (Fin k) ℂ) (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1)
    (h : (1 - Uᴴ * U).PosSemidef) (j : Fin k) : ∑ i, ‖(Vᴴ * U * V) i j‖^2 ≤ 1 := by
  have h' := h.conjTranspose_mul_mul_same V
  have e : Vᴴ * (1 - Uᴴ * U) * V = 1 - (Vᴴ * U * V)ᴴ * (Vᴴ * U * V) := by
    have e2 : (Vᴴ * U * V)ᴴ * (Vᴴ * U * V) = Vᴴ * (Uᴴ * U) * V := by
      calc _ = Vᴴ * Uᴴ * (V * Vᴴ) * U * V := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = _ := by rw [hV2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV1]
  rw [e] at h'
  have := h'.diag_nonneg (i := j)
  have e3 : ((Vᴴ * U * V)ᴴ * (Vᴴ * U * V)) j j = ((∑ i, ‖(Vᴴ * U * V) i j‖^2 : ℝ) : ℂ) := by
    simp only [Matrix.mul_apply (M := (Vᴴ * U * V)ᴴ), Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.mul_conj ((Vᴴ * U * V) i j)
    rw [Complex.normSq_eq_norm_sq] at this
    rw [mul_comm]
    simpa [Complex.star_def] using this
  rw [Matrix.sub_apply, e3, Matrix.one_apply_eq] at this
  have h3 := (Complex.nonneg_iff.mp this).1
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h3
  linarith

lemma tr_form {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hAh : Aᴴ = A) (g : Fin k → ℝ) :
    (A * Matrix.diagonal (fun i => (g i : ℂ)) * A * Matrix.diagonal (fun i => (g i : ℂ))).trace.re
      = ∑ i, ∑ j, ‖A i j‖^2 * (g i * g j) := by
  have hA' : ∀ i l, A l i = star (A i l) := by
    intro i l
    have := congrFun (congrFun hAh i) l
    rw [Matrix.conjTranspose_apply] at this
    rw [← this]; simp
  have e : ∀ i, (A * Matrix.diagonal (fun i => (g i : ℂ)) * A * Matrix.diagonal (fun i => (g i : ℂ))) i i
      = ((∑ l, ‖A i l‖^2 * (g i * g l) : ℝ) : ℂ) := by
    intro i
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, hA' i l]
    have := Complex.mul_conj (A i l)
    rw [Complex.normSq_eq_norm_sq] at this
    simp only [Complex.star_def]
    push_cast at this ⊢
    linear_combination ((g l : ℂ) * (g i : ℂ)) * this
  simp only [Matrix.trace, Matrix.diag, e, Complex.re_sum, Complex.ofReal_re]

lemma quad_conj {k : ℕ} (V A D : Matrix (Fin k) (Fin k) ℂ) (hV1 : Vᴴ * V = 1) :
    (V * A * Vᴴ) * (V * D * Vᴴ) * (V * A * Vᴴ) * (V * D * Vᴴ) = V * (A * D * A * D) * Vᴴ := by
  have h : ∀ X Y : Matrix (Fin k) (Fin k) ℂ, (V * X * Vᴴ) * (V * Y * Vᴴ) = V * (X * Y) * Vᴴ := by
    intro X Y
    calc _ = V * X * (Vᴴ * V) * Y * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h, h, h]

lemma core {k : ℕ} (S Δ : Matrix (Fin k) (Fin k) ℂ) (hS : S.PosSemidef) (hΔ : Δ.IsHermitian)
    (hp : (S + Δ).PosSemidef) (hm : (S - Δ).PosSemidef) (htr : S.trace = 1) :
    ((cfc (fun t : ℝ => |t|) Δ).trace.re) ^ 2 ≤ (Δ * Suzuki2026.invSqrt S * Δ * Suzuki2026.invSqrt S).trace.re := by
  obtain ⟨U, hUtr, hU1, hU2⟩ := exists_U Δ hΔ
  obtain ⟨hV1, hV2⟩ := eig_unitary hS.1
  have hSd : S = cd (hS.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
      (fun i => ((hS.1.eigenvalues i : ℝ) : ℂ)) := eig_spec hS.1
  have hinv : Suzuki2026.invSqrt S = cd (hS.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
      (fun i => (((√(hS.1.eigenvalues i))⁻¹ : ℝ) : ℂ)) := by
    unfold Suzuki2026.invSqrt
    rw [eig_cfc hS.1]
    congr 1
    funext i
    by_cases h : hS.1.eigenvalues i = 0 <;> simp [h]
  have hs0 : ∀ i, 0 ≤ hS.1.eigenvalues i := hS.eigenvalues_nonneg
  generalize (hS.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ) = V at *
  generalize hS.1.eigenvalues = s at *
  have hs1 : ∑ i, s i = 1 := by
    have := cd_trace V hV1 (fun i => (s i : ℂ))
    rw [← hSd, htr] at this
    exact_mod_cast this.symm
  obtain ⟨A, hA⟩ : ∃ A, A = Vᴴ * Δ * V := ⟨_, rfl⟩
  have hAh : Aᴴ = A := by
    rw [hA]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hΔ.eq,
      Matrix.mul_assoc]
  have hΔV : Δ = V * A * Vᴴ := by
    rw [hA]
    calc Δ = (V * Vᴴ) * Δ * (V * Vᴴ) := by rw [hV2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hd : Vᴴ * S * V = Matrix.diagonal (fun i => (s i : ℂ)) := by
    have := cd_conj V hV1 (fun i => (s i : ℂ))
    rwa [← hSd] at this
  have hp' : (Matrix.diagonal (fun i => (s i : ℂ)) + A).PosSemidef := by
    have := hp.conjTranspose_mul_mul_same V
    rwa [Matrix.mul_add, Matrix.add_mul, hd, ← hA] at this
  have hm' : (Matrix.diagonal (fun i => (s i : ℂ)) - A).PosSemidef := by
    have := hm.conjTranspose_mul_mul_same V
    rwa [Matrix.mul_sub, Matrix.sub_mul, hd, ← hA] at this
  have hb := entry_bound s hs0 A hAh hp' hm'
  have hmain := scalar_ineq s hs0 hs1 A (Vᴴ * U * V) hb hAh
    (row_bound V U hV1 hV2 hU1) (col_bound V U hV1 hV2 hU2)
  have hL : (cfc (fun t : ℝ => |t|) Δ).trace.re = ((Vᴴ * U * V) * A).trace.re := by
    rw [hUtr, hA]
    congr 1
    have : Vᴴ * U * V * (Vᴴ * Δ * V) = Vᴴ * (U * Δ) * V := by
      calc _ = Vᴴ * U * (V * Vᴴ) * Δ * V := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hV2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, tr_conj' V _ hV2]
  have hR : (Δ * Suzuki2026.invSqrt S * Δ * Suzuki2026.invSqrt S).trace.re =
      ∑ i, ∑ j, ‖A i j‖^2 * ((√(s i))⁻¹ * (√(s j))⁻¹) := by
    rw [hinv, ← tr_form A hAh]
    unfold cd
    conv_lhs => rw [hΔV]
    rw [quad_conj V A _ hV1, tr_conj V _ hV1]
  rw [hL, hR]
  exact hmain


namespace Suzuki2026
open Matrix

lemma chi_cases {n : ℕ} (i : Fin n) (x : Bits n) : chi i x = 1 ∨ chi i x = -1 := by
  unfold chi; split_ifs <;> simp

lemma psd_sum_aux {n k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x, IsDensity (ρ x)) (i : Fin n) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (avgState ρ + s • bitOp ρ i).PosSemidef := by
  have hN : (0:ℂ) ≤ ((2 ^ n : ℂ)⁻¹) := inv_nonneg.mpr (pow_nonneg (by norm_num) n)
  have : avgState ρ + s • bitOp ρ i = ((2 ^ n : ℂ)⁻¹) • ∑ x, (1 + s * chi i x) • ρ x := by
    unfold avgState bitOp
    simp only [add_smul, one_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, mul_smul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_comm s]
  rw [this]
  refine Matrix.PosSemidef.smul ?_ hN
  refine Matrix.posSemidef_sum _ (fun x _ => ?_)
  refine Matrix.PosSemidef.smul (hρ x).1 ?_
  rcases chi_cases i x with h | h <;> rcases hs with hs | hs <;> norm_num [h, hs]

lemma bitOp_herm {n k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x, IsDensity (ρ x)) (i : Fin n) : (bitOp ρ i).IsHermitian := by
  have h1 := (psd_sum_aux ρ hρ i 1 (Or.inl rfl)).1
  have h2 := (psd_sum_aux ρ hρ i (-1) (Or.inr rfl)).1
  have : bitOp ρ i = (1/2 : ℂ) • ((avgState ρ + (1:ℂ) • bitOp ρ i) - (avgState ρ + (-1:ℂ) • bitOp ρ i)) := by
    simp only [one_smul, neg_smul]; module
  rw [this]
  exact (h1.sub h2).smul (by simp [IsSelfAdjoint])


lemma square_law {n k : ℕ} (ρ : Bits n → Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x, IsDensity (ρ x)) (i : Fin n) :
    helstromBias ρ i ^ 2 ≤ pgmBias ρ i := by
  have hS : (avgState ρ).PosSemidef := by
    have := psd_sum_aux ρ hρ i 1 (Or.inl rfl)
    have h0 := psd_sum_aux ρ hρ i 1 (Or.inl rfl)
    have hN : (0:ℂ) ≤ ((2 ^ n : ℂ)⁻¹) := inv_nonneg.mpr (pow_nonneg (by norm_num) n)
    unfold avgState
    exact Matrix.PosSemidef.smul (Matrix.posSemidef_sum _ (fun x _ => (hρ x).1)) hN
  have htr : (avgState ρ).trace = 1 := by
    unfold avgState
    rw [Matrix.trace_smul, Matrix.trace_sum]
    simp only [fun x => (hρ x).2, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  exact core (avgState ρ) (bitOp ρ i) hS (bitOp_herm ρ hρ i)
    (by simpa using psd_sum_aux ρ hρ i 1 (Or.inl rfl))
    (by simpa [sub_eq_add_neg] using psd_sum_aux ρ hρ i (-1) (Or.inr rfl)) htr


end Suzuki2026

theorem solution {n k : ℕ} (ρ : Suzuki2026.Bits n → Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ x, Suzuki2026.IsDensity (ρ x)) (i : Fin n) :
    Suzuki2026.helstromBias ρ i ^ 2 ≤ Suzuki2026.pgmBias ρ i :=
  Suzuki2026.square_law ρ hρ i
