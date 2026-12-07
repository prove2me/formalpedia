-- Prove2me | solution 1 for ClassicalShadow.Linear.eq_S5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:16:25.274687+00:00
-- url     : https://prove2.me/submissions/ebe1dc83-1118-47f8-a1ae-21baaa39034a

import Mathlib
import Definitions.hex_05.hex_a6.Def_ClassicalShadow_Linear_Setting

open scoped ComplexOrder Matrix

namespace ClassicalShadow.Linear.EqS5Aux

variable {n : ℕ} {ι : Type} [Fintype ι]

lemma diagEntry_eq (E : Primitive n ι) (i : ι) (X : Op n) (b : Bits n) :
    diagEntry E i X b = diagFunctional E i b X := by
  simp [diagEntry, diagFunctional]

lemma diagEntry_conjTranspose (E : Primitive n ι) (i : ι) (X : Op n) (b : Bits n) :
    diagEntry E i Xᴴ b = star (diagEntry E i X b) := by
  have h : E.mat i * Xᴴ * star (E.mat i) = (E.mat i * X * star (E.mat i))ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  simp only [diagEntry, h, Matrix.conjTranspose_apply]

lemma trace_mul_rotProj (E : Primitive n ι) (i : ι) (Y : Op n) (b : Bits n) :
    (Y * rotProj E i b).trace = diagEntry E i Y b := by
  unfold rotProj diagEntry proj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_single]
  simp [Matrix.mul_assoc]

lemma measChannel_apply (E : Primitive n ι) (X : Op n) :
    measChannel E X = ∑ i, ∑ b, ((E.w.prob i : ℂ) * diagEntry E i X b) • rotProj E i b := by
  simp [measChannel, LinearMap.sum_apply, diagEntry_eq, mul_smul]

lemma trace_conjTranspose_mul_measChannel (E : Primitive n ι) (X : Op n) :
    (Xᴴ * measChannel E X).trace =
      ∑ i, ∑ b, ((E.w.prob i * Complex.normSq (diagEntry E i X b) : ℝ) : ℂ) := by
  rw [measChannel_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rotProj, diagEntry_conjTranspose,
    smul_eq_mul]
  push_cast
  rw [Complex.star_def, mul_assoc, Complex.mul_conj]

lemma diag_zero_of_measChannel_eq_zero (E : Primitive n ι) (X : Op n)
    (hX : measChannel E X = 0) (i : ι) (hi : 0 < E.w.prob i) (b : Bits n) :
    diagEntry E i X b = 0 := by
  have h := trace_conjTranspose_mul_measChannel E X
  rw [hX, Matrix.mul_zero, Matrix.trace_zero] at h
  have h' : ∑ i, ∑ b, (E.w.prob i * Complex.normSq (diagEntry E i X b)) = 0 := by
    exact_mod_cast h.symm
  have hnn : ∀ i b, 0 ≤ E.w.prob i * Complex.normSq (diagEntry E i X b) :=
    fun i b => mul_nonneg (E.w.nonneg i) (Complex.normSq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun b _ => hnn i b)).1 h' i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn i b)).1 h1 b (Finset.mem_univ _)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hi.ne'
  · exact Complex.normSq_eq_zero.1 h3

lemma exists_pos (E : Primitive n ι) : ∃ i, 0 < E.w.prob i := by
  by_contra h
  push Not at h
  have : ∑ i, E.w.prob i ≤ 0 := Finset.sum_nonpos fun i _ => h i
  rw [E.w.sum_eq_one] at this
  norm_num at this

lemma sum_diagEntry (E : Primitive n ι) (i : ι) (X : Op n) :
    ∑ b, diagEntry E i X b = X.trace := by
  change (E.mat i * X * star (E.mat i)).trace = X.trace
  rw [Matrix.trace_mul_cycle, Primitive.mat]
  simp

lemma one_add_smul_posSemidef (A : Op n) (hA : A.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ ((1 : Op n) + (t : ℂ) • A).PosSemidef := by
  set s : ℝ := ∑ j, |hA.eigenvalues j|
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨1 / (1 + s), by positivity, ?_⟩
  have hspec := hA.spectral_theorem
  have key : (1 : Op n) + (((1 / (1 + s) : ℝ)) : ℂ) • A =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun j => (((1 + (1 / (1 + s)) * hA.eigenvalues j : ℝ)) : ℂ)) := by
    conv_lhs => rw [hspec]
    rw [← map_one (Unitary.conjStarAlgAut ℂ (Op n) hA.eigenvectorUnitary), ← map_smul, ← map_add]
    congr 1
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  rw [key, Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro j
  have hj : |hA.eigenvalues j| ≤ s :=
    Finset.single_le_sum (f := fun j => |hA.eigenvalues j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
  have : 0 ≤ 1 + 1 / (1 + s) * hA.eigenvalues j := by
    have h1 : -(1 + s) ≤ hA.eigenvalues j := by
      have := neg_abs_le (hA.eigenvalues j); linarith
    rw [div_mul_eq_mul_div, one_mul, ← sub_nonneg]
    have : 0 ≤ (hA.eigenvalues j + (1 + s)) / (1 + s) := div_nonneg (by linarith) (by linarith)
    calc (0 : ℝ) ≤ (hA.eigenvalues j + (1 + s)) / (1 + s) := this
      _ = 1 + hA.eigenvalues j / (1 + s) - 0 := by field_simp; ring
  exact_mod_cast this

lemma hermitian_eq_zero (E : Primitive n ι) (hE : TomographicallyComplete E) (A : Op n)
    (hA : A.IsHermitian) (hd : ∀ i, 0 < E.w.prob i → ∀ b, diagEntry E i A b = 0) : A = 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_pos E
  have htr : A.trace = 0 := by
    rw [← sum_diagEntry E i₀]; exact Finset.sum_eq_zero fun b _ => hd i₀ hi₀ b
  obtain ⟨t, ht, hpsd⟩ := one_add_smul_posSemidef A hA
  set D : ℂ := (Fintype.card (Bits n) : ℂ)
  have hDpos : (0 : ℝ) < Fintype.card (Bits n) := by exact_mod_cast Fintype.card_pos
  have hD : D ≠ 0 := by
    simp only [D]; exact_mod_cast hDpos.ne'
  have hDinv : (0 : ℂ) ≤ D⁻¹ := by
    simp only [D]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact_mod_cast (inv_pos.2 hDpos).le
  let ρ : Op n := D⁻¹ • (1 : Op n)
  let σ : Op n := D⁻¹ • ((1 : Op n) + (t : ℂ) • A)
  have hρ : WildeQIT.IsDensityOperator ρ := by
    refine ⟨Matrix.PosSemidef.one.smul hDinv, ?_⟩
    simp [ρ, Matrix.trace_one, D]
  have hσ : WildeQIT.IsDensityOperator σ := by
    refine ⟨hpsd.smul hDinv, ?_⟩
    simp [σ, Matrix.trace_add, Matrix.trace_one, htr, D]
  have hσρ : σ = ρ := by
    by_contra hne
    obtain ⟨i, hi, b, hb⟩ := hE σ ρ hσ hρ hne
    apply hb
    show diagEntry E i (D⁻¹ • (1 + (t : ℂ) • A)) b = diagEntry E i (D⁻¹ • 1) b
    rw [diagEntry_eq, diagEntry_eq, map_smul, map_smul, map_add, map_smul, ← diagEntry_eq E i A,
      hd i hi b, smul_zero, add_zero]
  have h2 : (D⁻¹ * (t : ℂ)) • A = 0 := by
    have : σ - ρ = (D⁻¹ * (t : ℂ)) • A := by
      simp only [σ, ρ, smul_add, mul_smul]; abel
    rw [← this, hσρ, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · exfalso
    rcases mul_eq_zero.1 h with h | h
    · exact inv_ne_zero hD h
    · exact ht.ne' (by exact_mod_cast h)
  · exact h


theorem measChannel_isUnit' (E : Primitive n ι)
    (hE : TomographicallyComplete E) : IsUnit (measChannel E) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  have hd := diag_zero_of_measChannel_eq_zero E X hX
  have hdH : ∀ i, 0 < E.w.prob i → ∀ b, diagEntry E i Xᴴ b = 0 := by
    intro i hi b; rw [diagEntry_conjTranspose, hd i hi b, star_zero]
  have hA : X + Xᴴ = 0 := by
    apply hermitian_eq_zero E hE
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_add, add_comm]
    · intro i hi b
      rw [diagEntry_eq, map_add, ← diagEntry_eq, ← diagEntry_eq, hd i hi b, hdH i hi b, add_zero]
  have hB : Complex.I • (X - Xᴴ) = 0 := by
    apply hermitian_eq_zero E hE
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
      rw [neg_smul, ← smul_neg, neg_sub]
    · intro i hi b
      rw [diagEntry_eq, map_smul, map_sub, ← diagEntry_eq, ← diagEntry_eq, hd i hi b,
        hdH i hi b, sub_zero, smul_zero]
  have hB' : X - Xᴴ = 0 := (smul_eq_zero.1 hB).resolve_left Complex.I_ne_zero
  have : (2 : ℂ) • X = 0 := by
    rw [two_smul]
    calc X + X = (X + Xᴴ) + (X - Xᴴ) := by abel
      _ = 0 := by rw [hA, hB', add_zero]
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

lemma trace_rotProj (E : Primitive n ι) (i : ι) (b : Bits n) : (rotProj E i b).trace = 1 := by
  have h := trace_mul_rotProj E i 1 b
  rw [Matrix.one_mul] at h
  rw [h, diagEntry, Matrix.mul_one, Primitive.mat,
    (Matrix.mem_unitaryGroup_iff).1 (E.U i).2, Matrix.one_apply_eq]

lemma trace_measChannel (E : Primitive n ι) (X : Op n) : (measChannel E X).trace = X.trace := by
  rw [measChannel_apply, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul, trace_rotProj, smul_eq_mul, mul_one,
    ← Finset.mul_sum, sum_diagEntry, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, E.w.sum_eq_one, Complex.ofReal_one, one_mul]

lemma measChannel_inv_apply (E : Primitive n ι) (hE : TomographicallyComplete E) (Y : Op n) :
    measChannel E (measChannelInv E Y) = Y := by
  have h := Ring.mul_inverse_cancel _ (measChannel_isUnit' (n := n) (ι := ι) E hE)
  exact LinearMap.congr_fun h Y

lemma inv_measChannel_apply (E : Primitive n ι) (hE : TomographicallyComplete E) (Y : Op n) :
    measChannelInv E (measChannel E Y) = Y := by
  have h := Ring.inverse_mul_cancel _ (measChannel_isUnit' (n := n) (ι := ι) E hE)
  exact LinearMap.congr_fun h Y

lemma diagEntry_real (E : Primitive n ι) (i : ι) (ρ : Op n) (hρ : ρ.IsHermitian) (b : Bits n) :
    ((diagEntry E i ρ b).re : ℂ) = diagEntry E i ρ b := by
  have h := diagEntry_conjTranspose E i ρ b
  rw [hρ.eq] at h
  exact Complex.conj_eq_iff_re.1 h.symm

lemma shadow_trace_unbiased' {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hE : TomographicallyComplete E) (ρ : Op n) (hρ : WildeQIT.IsDensityOperator ρ) :
    (∀ ω : ι × Bits n, (shadow E ω).trace = 1) ∧
      ∑ ω : ι × Bits n, ((snapProb E ρ ω : ℝ) : ℂ) • shadow E ω = ρ := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [shadow, ← trace_measChannel E, measChannel_inv_apply E hE, trace_rotProj]
  · simp_rw [shadow, ← map_smul, ← map_sum]
    conv_rhs => rw [← inv_measChannel_apply E hE ρ]
    congr 1
    rw [measChannel_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    rw [snapProb, Complex.ofReal_mul, diagEntry_real E i ρ hρ.1.isHermitian]

end ClassicalShadow.Linear.EqS5Aux

open ClassicalShadow.Linear ClassicalShadow.Linear.EqS5Aux in
theorem solution {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hE : TomographicallyComplete E) (ρ : Op n) (hρ : WildeQIT.IsDensityOperator ρ)
    (O : Op n) (hO : O.IsHermitian) :
    snapMean E ρ O = (O * ρ).trace.re := by
  conv_rhs => rw [← (shadow_trace_unbiased' E hE ρ hρ).2]
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, snapEstimate]
