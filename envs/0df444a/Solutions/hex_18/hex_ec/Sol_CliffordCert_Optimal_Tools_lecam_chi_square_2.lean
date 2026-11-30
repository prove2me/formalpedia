-- Prove2me | solution 2 for CliffordCert.Optimal.Tools.lecam_chi_square
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:26:19.916264+00:00
-- url     : https://prove2.me/submissions/be4aab24-fcd7-4a56-b28b-33c1eae9361f

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open CliffordCert.Optimal
namespace LCAux
variable {J : Type} [Fintype J]
lemma ts_mul {m : ℕ} (A B : Fin m → Mat J) :
    tensorStates A * tensorStates B = tensorStates (fun j => A j * B j) := by
  ext x y
  simp only [tensorStates, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun j w => A j (x j) w * B j w (y j))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.prod_mul_distrib]
lemma ts_trace {m : ℕ} (A : Fin m → Mat J) :
    Matrix.trace (tensorStates A) = ∏ j, Matrix.trace (A j) := by
  simp only [tensorStates, Matrix.trace, Matrix.diag]
  rw [Fintype.prod_sum (fun j w => A j w w)]
lemma ts_conj {m : ℕ} (A : Fin m → Mat J) :
    (tensorStates A)ᴴ = tensorStates (fun j => (A j)ᴴ) := by
  ext x y
  simp [tensorStates, Matrix.conjTranspose_apply]
lemma ts_one [DecidableEq J] {m : ℕ} : tensorStates (fun _ : Fin m => (1 : Mat J)) = 1 := by
  ext x y
  simp only [tensorStates, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
lemma ts_herm {m : ℕ} (A : Fin m → Mat J) (h : ∀ j, (A j).IsHermitian) :
    (tensorStates A).IsHermitian := by
  unfold Matrix.IsHermitian; rw [ts_conj]; congr 1; funext j; exact (h j).eq
lemma cs_trace {I : Type} [Fintype I] (P Q : Mat I) :
    (Matrix.trace (Pᴴ * Q)).re ^ 2 ≤
      (Matrix.trace (Pᴴ * P)).re * (Matrix.trace (Qᴴ * Q)).re := by
  have key : ∀ t : ℝ, 0 ≤ (Matrix.trace (Qᴴ * Q)).re * (t * t) +
      (-2 * (Matrix.trace (Pᴴ * Q)).re) * t + (Matrix.trace (Pᴴ * P)).re := by
    intro t
    have h0 : 0 ≤ (Matrix.trace ((P - (t : ℂ) • Q)ᴴ * (P - (t : ℂ) • Q))).re := by
      have := (Matrix.posSemidef_conjTranspose_mul_self (P - (t : ℂ) • Q)).trace_nonneg
      exact (Complex.nonneg_iff.mp this).1
    have hQP : (Matrix.trace (Qᴴ * P)).re = (Matrix.trace (Pᴴ * Q)).re := by
      have : Matrix.trace (Qᴴ * P) = star (Matrix.trace (Pᴴ * Q)) := by
        rw [← Matrix.trace_conjTranspose]; simp [Matrix.conjTranspose_mul]
      rw [this]; simp
    have e : (P - (t : ℂ) • Q)ᴴ * (P - (t : ℂ) • Q) =
        Pᴴ * P - (t : ℂ) • (Qᴴ * P) - (t : ℂ) • (Pᴴ * Q) + ((t : ℂ) * t) • (Qᴴ * Q) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
      module
    rw [e] at h0
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Complex.add_re,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_zero, hQP, Complex.mul_im, add_zero] at h0
    nlinarith [h0]
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]
lemma trace_mul_psd {I : Type} [Fintype I] [DecidableEq I] (A B : Mat I)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (Matrix.trace (A * B)).re := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1
lemma trace_herm_im {I : Type} [Fintype I] (H K : Mat I) (hH : H.IsHermitian)
    (hK : K.IsHermitian) : (Matrix.trace (H * K)).im = 0 := by
  have : star (Matrix.trace (H * K)) = Matrix.trace (H * K) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, hK.eq,
      Matrix.trace_mul_comm]
  have h2 := congrArg Complex.im this
  simp at h2
  linarith
lemma chan_psd {I : Type} [Fintype I] [DecidableEq I] (Φ : Mat I →ₗ[ℂ] Mat J)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (ρ : Mat I) (hρ : ρ.PosSemidef) :
    (Φ ρ).PosSemidef := by
  have h1 := hΦ.1 1 (ρ.submatrix Prod.snd Prod.snd) (hρ.submatrix _)
  have h2 := h1.submatrix (fun j : J => ((0 : Fin 1), j))
  convert h2 using 1
  ext a b
  simp only [Matrix.submatrix_apply, QAlgorithms.idTensorSuperop]
  rfl
lemma chan_state_trace {I : Type} [Fintype I] [DecidableEq I] (Φ : Mat I →ₗ[ℂ] Mat J)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (ρ : Mat I) (hρ : IsState ρ) :
    Matrix.trace (Φ ρ) = 1 := by rw [hΦ.2]; exact hρ.2
lemma tr_whiten [DecidableEq J] {a b S R : Mat J} (hab : a * b = 1) (hba : b * a = 1)
    (hS : S = a * (a * (a * a))) :
    Matrix.trace (b * S * b * (b * R * b)) = Matrix.trace R ∧
    Matrix.trace (b * R * b * (b * S * b)) = Matrix.trace R := by
  have hbb : b * b * S * b * b = 1 := by
    have hbaX : ∀ X : Mat J, b * (a * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hba, Matrix.one_mul]
    have habX : ∀ X : Mat J, a * (b * X) = X := fun X => by
      rw [← Matrix.mul_assoc, hab, Matrix.one_mul]
    rw [hS]; simp only [Matrix.mul_assoc, hbaX, hab, Matrix.mul_one]
  have h1 : Matrix.trace (b * S * b * (b * R * b)) = Matrix.trace R := by
    rw [show b * S * b * (b * R * b) = (b * S * b * b) * (R * b) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show R * b * (b * S * b * b) = R * (b * b * S * b * b) by simp only [Matrix.mul_assoc],
      hbb, Matrix.mul_one]
  refine ⟨h1, ?_⟩
  rw [Matrix.trace_mul_comm]; exact h1
lemma lecam {I : Type} [Fintype I] [DecidableEq I] [DecidableEq J] {m : ℕ}
    (Φ : Fin m → (Mat I →ₗ[ℂ] Mat J))
    (hΦ : ∀ j, WildeQIT.EntBreaking.IsQuantumChannel (Φ j))
    (σ : Mat I) (hσ : IsState σ) (b : Fin m → Mat J) (hb : ∀ j, (b j).PosDef)
    (hbS : ∀ j, b j * b j * b j * b j * Φ j σ = 1)
    (E : Mat (Fin m → J)) (hE : IsEffect E)
    {Z : Type} [Fintype Z] [Nonempty Z] (ρ : Z → Mat I) (hρ : ∀ z, IsState (ρ z)) :
    (born (tensorStates fun j => Φ j σ) E -
        (∑ z, born (tensorStates fun j => Φ j (ρ z)) E) / (Fintype.card Z : ℝ)) ^ 2 ≤
      (∑ z, ∑ z', ∏ j, (Matrix.trace (b j * Φ j (ρ z) * b j *
          (b j * Φ j (ρ z') * b j))).re) / (Fintype.card Z : ℝ) ^ 2 - 1 := by
  have hdet : ∀ j, IsUnit (b j).det := fun j =>
    (Matrix.isUnit_iff_isUnit_det _).mp (hb j).isUnit
  set a : Fin m → Mat J := fun j => (b j)⁻¹ with ha_def
  have hab : ∀ j, a j * b j = 1 := fun j => Matrix.nonsing_inv_mul _ (hdet j)
  have hba : ∀ j, b j * a j = 1 := fun j => Matrix.mul_nonsing_inv _ (hdet j)
  have hS : ∀ j, Φ j σ = a j * (a j * (a j * a j)) := by
    intro j
    have := Matrix.inv_eq_right_inv (hbS j)
    rw [← this]; simp only [ha_def, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hbH : ∀ j, (b j).IsHermitian := fun j => (hb j).isHermitian
  have haH : ∀ j, (a j).IsHermitian := fun j => (hbH j).inv
  have hSpsd : ∀ j, (Φ j σ).PosSemidef := fun j => chan_psd _ (hΦ j) _ hσ.1
  have hRpsd : ∀ j z, (Φ j (ρ z)).PosSemidef := fun j z => chan_psd _ (hΦ j) _ (hρ z).1
  have hStr : ∀ j, Matrix.trace (Φ j σ) = 1 := fun j => chan_state_trace _ (hΦ j) _ hσ
  have hRtr : ∀ j z, Matrix.trace (Φ j (ρ z)) = 1 := fun j z =>
    chan_state_trace _ (hΦ j) _ (hρ z)
  set k : ℝ := (Fintype.card Z : ℝ) with hk
  have hkpos : 0 < k := by rw [hk]; exact_mod_cast Fintype.card_pos
  set Bb := tensorStates b with hBb
  set Ab := tensorStates a with hAb
  set N := tensorStates (fun j => Φ j σ) with hN
  set Y : Z → Mat (Fin m → J) := fun z => tensorStates (fun j => Φ j (ρ z)) with hY
  set X := N - k⁻¹ • ∑ z, Y z with hX
  have hAB : Ab * Bb = 1 := by rw [hAb, hBb, ts_mul]; simp only [hab]; exact ts_one
  have hBA : Bb * Ab = 1 := by rw [hAb, hBb, ts_mul]; simp only [hba]; exact ts_one
  have hBH : Bb.IsHermitian := ts_herm _ hbH
  have hAH : Ab.IsHermitian := ts_herm _ haH
  have hNH : N.IsHermitian := ts_herm _ (fun j => (hSpsd j).isHermitian)
  have hYH : ∀ z, (Y z).IsHermitian := fun z => ts_herm _ (fun j => (hRpsd j z).isHermitian)
  have hXH : X.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hX, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, hNH.eq]
    simp only [star_trivial]
    congr 2; exact Finset.sum_congr rfl (fun z _ => (hYH z).eq)
  have step1 : born N E - (∑ z, born (Y z) E) / k = (Matrix.trace (X * E)).re := by
    rw [hX, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.sum_mul, Matrix.trace_sum, Complex.sub_re, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_sum]
    unfold born; rw [div_eq_inv_mul]
  set P := Bb * X * Bb with hP
  set Q := Ab * E * Ab with hQ
  have step2 : Matrix.trace (X * E) = Matrix.trace (P * Q) := by
    rw [hP, hQ, show Bb * X * Bb * (Ab * E * Ab) = Bb * (X * Bb * (Ab * E * Ab)) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm Bb,
      show X * Bb * (Ab * E * Ab) * Bb = X * (Bb * Ab) * E * (Ab * Bb) by
      simp only [Matrix.mul_assoc], hAB, hBA, Matrix.mul_one, Matrix.mul_one]
  have hPH : P.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hBH.eq, hXH.eq, Matrix.mul_assoc]
  have hQH : Q.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hQ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAH.eq, hE.1.isHermitian.eq,
      Matrix.mul_assoc]
  have cs := cs_trace P Q
  rw [hPH.eq, hQH.eq] at cs
  have hPP0 : 0 ≤ (Matrix.trace (P * P)).re := by
    have := (Matrix.posSemidef_conjTranspose_mul_self P).trace_nonneg
    rw [hPH.eq] at this; exact (Complex.nonneg_iff.mp this).1
  set G := Ab * Ab with hG
  have hGH : G.IsHermitian := by
    unfold Matrix.IsHermitian; rw [hG, Matrix.conjTranspose_mul, hAH.eq]
  have hQQ : Matrix.trace (Q * Q) = Matrix.trace (G * E * G * E) := by
    rw [hQ, hG, show Ab * E * Ab * (Ab * E * Ab) = (Ab * E * Ab * (Ab * E)) * Ab by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hGEG : (G * E * G).PosSemidef := by
    have := hE.1.conjTranspose_mul_mul_same G
    rwa [hGH.eq] at this
  have hGG : (G * G).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self G
    rwa [hGH.eq] at this
  have h1E := trace_mul_psd _ _ hGEG hE.2
  have h2E := trace_mul_psd _ _ hGG hE.2
  have hGGtr : Matrix.trace (G * G) = 1 := by
    rw [hG, hAb]; simp only [ts_mul]; rw [ts_trace]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [show a j * a j * (a j * a j) = Φ j σ by rw [hS j]; simp only [Matrix.mul_assoc]]
    exact hStr j
  have hQQ1 : (Matrix.trace (Q * Q)).re ≤ 1 := by
    rw [hQQ]
    have e1 : Matrix.trace (G * E * G * (1 - E)) =
        Matrix.trace (G * E * G) - Matrix.trace (G * E * G * E) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    have e2 : Matrix.trace (G * G * (1 - E)) =
        Matrix.trace (G * G) - Matrix.trace (G * E * G) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.mul_assoc G G E,
        Matrix.trace_mul_comm G (G * E)]
    rw [e1, Complex.sub_re] at h1E
    rw [e2, Complex.sub_re, hGGtr] at h2E
    simp at h2E
    linarith
  have hQQ0 : 0 ≤ (Matrix.trace (Q * Q)).re := by
    have := (Matrix.posSemidef_conjTranspose_mul_self Q).trace_nonneg
    rw [hQH.eq] at this; exact (Complex.nonneg_iff.mp this).1
  have hwh : ∀ j, ∀ R : Mat J,
      Matrix.trace (b j * Φ j σ * b j * (b j * R * b j)) = Matrix.trace R ∧
      Matrix.trace (b j * R * b j * (b j * Φ j σ * b j)) = Matrix.trace R :=
    fun j R => tr_whiten (hab j) (hba j) (hS j)
  have tNN : Matrix.trace (Bb * N * Bb * (Bb * N * Bb)) = 1 := by
    rw [hBb, hN]; simp only [ts_mul, ts_trace]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [(hwh j _).1, hStr j]
  have tNY : ∀ z, Matrix.trace (Bb * N * Bb * (Bb * Y z * Bb)) = 1 := by
    intro z
    rw [hBb, hN, hY]; simp only [ts_mul, ts_trace]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [(hwh j _).1, hRtr j z]
  have tYN : ∀ z, Matrix.trace (Bb * Y z * Bb * (Bb * N * Bb)) = 1 := by
    intro z
    rw [hBb, hN, hY]; simp only [ts_mul, ts_trace]
    refine Finset.prod_eq_one (fun j _ => ?_)
    rw [(hwh j _).2, hRtr j z]
  have tYY : ∀ z z', Matrix.trace (Bb * Y z * Bb * (Bb * Y z' * Bb)) =
      ∏ j, Matrix.trace (b j * Φ j (ρ z) * b j * (b j * Φ j (ρ z') * b j)) := by
    intro z z'
    rw [hBb, hY]; simp only [ts_mul, ts_trace]
  have hPexp : P = Bb * N * Bb - k⁻¹ • ∑ z, Bb * Y z * Bb := by
    rw [hP, hX, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]
  have hPP : Matrix.trace (P * P) =
      ((k⁻¹ ^ 2 : ℝ) : ℂ) * ∑ z, ∑ z', Matrix.trace (Bb * Y z * Bb * (Bb * Y z' * Bb)) - 1 := by
    rw [hPexp]
    set n0 := Bb * N * Bb
    set pp : Z → Mat (Fin m → J) := fun z => Bb * Y z * Bb with hpp
    have hkc : ((Fintype.card Z : ℕ) : ℂ) = (k : ℂ) := by rw [hk]; push_cast; rfl
    have A1 : Matrix.trace (n0 * ∑ z, pp z) = (k : ℂ) := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      simp only [hpp, tNY, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hkc]
    have A2 : Matrix.trace ((∑ z, pp z) * n0) = (k : ℂ) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      simp only [hpp, tYN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hkc]
    have A3 : Matrix.trace ((∑ z, pp z) * (∑ z, pp z)) =
        ∑ z, ∑ z', Matrix.trace (pp z * pp z') := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Matrix.mul_sum, Matrix.trace_sum]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.trace_sub, Matrix.trace_smul, A1, A2, A3, tNN]
    simp only [Complex.real_smul, hpp]
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    push_cast
    field_simp
    ring
  have hre : ∀ z z', (∏ j, Matrix.trace (b j * Φ j (ρ z) * b j * (b j * Φ j (ρ z') * b j))).re
      = ∏ j, (Matrix.trace (b j * Φ j (ρ z) * b j * (b j * Φ j (ρ z') * b j))).re := by
    intro z z'
    have him : ∀ j, (Matrix.trace (b j * Φ j (ρ z) * b j * (b j * Φ j (ρ z') * b j))).im = 0 := by
      intro j
      apply trace_herm_im
      · unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hbH j).eq,
          (hRpsd j z).isHermitian.eq, Matrix.mul_assoc]
      · unfold Matrix.IsHermitian
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hbH j).eq,
          (hRpsd j z').isHermitian.eq, Matrix.mul_assoc]
    have : (∏ j, Matrix.trace (b j * Φ j (ρ z) * b j * (b j * Φ j (ρ z') * b j))) =
        ((∏ j, (Matrix.trace (b j * Φ j (ρ z) * b j * (b j * Φ j (ρ z') * b j))).re : ℝ) : ℂ) := by
      push_cast
      exact Finset.prod_congr rfl (fun j _ => Complex.ext (by simp) (by simp [him j]))
    rw [this, Complex.ofReal_re]
  have hPPre : (Matrix.trace (P * P)).re = (∑ z, ∑ z', ∏ j, (Matrix.trace (b j * Φ j (ρ z) * b j *
          (b j * Φ j (ρ z') * b j))).re) / k ^ 2 - 1 := by
    rw [hPP, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.one_re]
    simp only [Complex.re_sum, tYY, hre]
    rw [inv_pow, inv_mul_eq_div]
  have hL : born N E - (∑ z, born (Y z) E) / k = (Matrix.trace (P * Q)).re := by
    rw [step1, step2]
  calc (born (tensorStates fun j => Φ j σ) E -
        (∑ z, born (tensorStates fun j => Φ j (ρ z)) E) / (Fintype.card Z : ℝ)) ^ 2
      = (Matrix.trace (P * Q)).re ^ 2 := by rw [← hL]
    _ ≤ (Matrix.trace (P * P)).re * (Matrix.trace (Q * Q)).re := cs
    _ ≤ (Matrix.trace (P * P)).re * 1 := mul_le_mul_of_nonneg_left hQQ1 hPP0
    _ = _ := by rw [mul_one, hPPre]
end LCAux
theorem solution {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {m : ℕ} (Φ : Fin m → (Mat I →ₗ[ℂ] Mat J))
    (hΦ : ∀ j, WildeQIT.EntBreaking.IsQuantumChannel (Φ j))
    (σ : Mat I) (hσ : IsState σ) (b : Fin m → Mat J) (hb : ∀ j, (b j).PosDef)
    (hbS : ∀ j, b j * b j * b j * b j * Φ j σ = 1)
    (E : Mat (Fin m → J)) (hE : IsEffect E)
    {Z : Type} [Fintype Z] [Nonempty Z] (ρ : Z → Mat I) (hρ : ∀ z, IsState (ρ z)) :
    (born (tensorStates fun j => Φ j σ) E -
        (∑ z, born (tensorStates fun j => Φ j (ρ z)) E) / (Fintype.card Z : ℝ)) ^ 2 ≤
      (∑ z, ∑ z', ∏ j, (Matrix.trace (b j * Φ j (ρ z) * b j *
          (b j * Φ j (ρ z') * b j))).re) / (Fintype.card Z : ℝ) ^ 2 - 1 :=
  LCAux.lecam Φ hΦ σ hσ b hb hbS E hE ρ hρ
