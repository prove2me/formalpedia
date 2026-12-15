-- Prove2me | solution 1 for ClassicalShadow.Linear.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:13:40.178547+00:00
-- url     : https://prove2.me/submissions/98105e3d-5080-4dcb-9ffd-dd5949f799d4

import Mathlib
import Definitions.hex_05.hex_a6.Def_ClassicalShadow_Linear_Setting

open scoped ComplexOrder Matrix
open Classical

namespace ClassicalShadow.Linear
variable {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)

lemma mat_star_mul (i : ι) : star (E.mat i) * E.mat i = 1 := by
  exact Unitary.star_mul_self_of_mem (E.U i).2
lemma mat_mul_star (i : ι) : E.mat i * star (E.mat i) = 1 := by
  exact Unitary.mul_star_self_of_mem (E.U i).2

lemma diag_conj (i : ι) (X : Op n) (b : Bits n) :
    diagEntry E i (star X) b = star (diagEntry E i X b) := by
  unfold diagEntry
  have : E.mat i * star X * star (E.mat i) = star (E.mat i * X * star (E.mat i)) := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [this]; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]

lemma diag_add (i : ι) (X Y : Op n) (b : Bits n) :
    diagEntry E i (X + Y) b = diagEntry E i X b + diagEntry E i Y b := by
  simp [diagEntry, Matrix.mul_add, Matrix.add_mul]

lemma diag_smul (i : ι) (c : ℂ) (X : Op n) (b : Bits n) :
    diagEntry E i (c • X) b = c * diagEntry E i X b := by
  simp [diagEntry]

lemma diag_sub (i : ι) (X Y : Op n) (b : Bits n) :
    diagEntry E i (X - Y) b = diagEntry E i X b - diagEntry E i Y b := by
  simp [diagEntry, Matrix.mul_sub, Matrix.sub_mul]

lemma diag_one (i : ι) (b : Bits n) : diagEntry E i (1 : Op n) b = 1 := by
  simp [diagEntry, mat_mul_star]

lemma diag_sum (i : ι) (X : Op n) : ∑ b, diagEntry E i X b = X.trace := by
  change (E.mat i * X * star (E.mat i)).trace = X.trace
  rw [Matrix.trace_mul_cycle, mat_star_mul, Matrix.one_mul]

lemma diag_nonneg_of_psd (i : ι) (X : Op n) (hX : X.PosSemidef) (b : Bits n) :
    0 ≤ diagEntry E i X b := by
  have := hX.mul_mul_conjTranspose_same (E.mat i)
  exact this.diag_nonneg

lemma rotProj_trace (i : ι) (b : Bits n) : (rotProj E i b).trace = 1 := by
  unfold rotProj proj
  rw [Matrix.trace_mul_cycle, mat_mul_star, Matrix.one_mul]
  simp

lemma rotProj_sum (i : ι) : ∑ b, rotProj E i b = 1 := by
  unfold rotProj proj
  rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.sum_single_one]
  simp [mat_star_mul]

lemma trace_mul_rotProj (i : ι) (b : Bits n) (X : Op n) :
    (X * rotProj E i b).trace = diagEntry E i X b := by
  unfold rotProj proj diagEntry
  have : (X * (star (E.mat i) * Matrix.single b b 1 * E.mat i)).trace
      = ((E.mat i * X * star (E.mat i)) * Matrix.single b b 1).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_single]
  simp

lemma meas_apply (X : Op n) :
    measChannel E X = ∑ i, ∑ b, ((E.w.prob i : ℂ) * diagEntry E i X b) • rotProj E i b := by
  unfold measChannel
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_smul]
  rfl

lemma trace_mul_meas (X Y : Op n) :
    (X * measChannel E Y).trace =
      ∑ i, ∑ b, (E.w.prob i : ℂ) * diagEntry E i Y b * diagEntry E i X b := by
  rw [meas_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rotProj, smul_eq_mul]

lemma trace_meas (X : Op n) : (measChannel E X).trace = X.trace := by
  rw [meas_apply, Matrix.trace_sum]
  have : ∀ i, (∑ b, ((E.w.prob i : ℂ) * diagEntry E i X b) • rotProj E i b).trace
      = (E.w.prob i : ℂ) * X.trace := by
    intro i
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, rotProj_trace, smul_eq_mul, mul_one, ← Finset.mul_sum, diag_sum]
  simp_rw [this, ← Finset.sum_mul]
  have h1 : ∑ i, (E.w.prob i : ℂ) = 1 := by
    exact_mod_cast E.w.sum_eq_one
  rw [h1, one_mul]

lemma rotProj_star (i : ι) (b : Bits n) : star (rotProj E i b) = rotProj E i b := by
  unfold rotProj proj
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma meas_star (X : Op n) : measChannel E (star X) = star (measChannel E X) := by
  rw [meas_apply, meas_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_smul, rotProj_star, diag_conj]
  simp [Complex.star_def]

lemma exists_pos_weight : ∃ i, 0 < E.w.prob i := by
  by_contra h
  push_neg at h
  have : ∑ i, E.w.prob i = 0 :=
    Finset.sum_eq_zero fun i _ => le_antisymm (h i) (E.w.nonneg i)
  rw [E.w.sum_eq_one] at this; exact one_ne_zero this

lemma herm_zero (hE : TomographicallyComplete E) {A : Op n} (hA : A.IsHermitian)
    (hd : ∀ i, 0 < E.w.prob i → ∀ b, diagEntry E i A b = 0) : A = 0 := by
  by_contra hne
  obtain ⟨i0, hi0⟩ := exists_pos_weight E
  have htr : A.trace = 0 := by
    rw [← diag_sum E i0 A]; exact Finset.sum_eq_zero fun b _ => hd i0 hi0 b
  have hcard : (0 : ℝ) < Fintype.card (Bits n) := by exact_mod_cast Fintype.card_pos
  set c : ℝ := 1 / Fintype.card (Bits n) with hc
  have hcpos : 0 < c := by positivity
  set lam := hA.eigenvalues with hlam
  set S : ℝ := ∑ j, |lam j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  set t : ℝ := c / (1 + S) with ht
  have htpos : 0 < t := by positivity
  have htS : ∀ j, t * |lam j| ≤ c := by
    intro j
    have h1 : |lam j| ≤ S := Finset.single_le_sum (f := fun j => |lam j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    calc t * |lam j| ≤ t * S := mul_le_mul_of_nonneg_left h1 htpos.le
      _ = c * (S / (1 + S)) := by rw [ht]; ring
      _ ≤ c * 1 := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        rw [div_le_one (by positivity)]; linarith
      _ = c := mul_one c
  set V := hA.eigenvectorUnitary with hV
  have hspec := hA.spectral_theorem
  have hVV : (V : Op n) * star (V : Op n) = 1 := Unitary.mul_star_self_of_mem V.2
  have hD : ((c : ℂ) • (1 : Op n) + (t : ℂ) • A) =
      (V : Op n) * Matrix.diagonal (fun j => ((c + t * lam j : ℝ) : ℂ)) * star (V : Op n) := by
    have e1 : Matrix.diagonal (fun j => ((c + t * lam j : ℝ) : ℂ)) =
        (c : ℂ) • (1 : Op n) + (t : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ lam) := by
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [Matrix.diagonal, hxy]
    rw [e1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_one, hVV]
    congr 2
  have hpsd : ((c : ℂ) • (1 : Op n) + (t : ℂ) • A).PosSemidef := by
    rw [hD]
    have hdiag : (Matrix.diagonal (fun j => ((c + t * lam j : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro j
      apply Complex.zero_le_real.2
      have := htS j
      have := neg_abs_le (lam j)
      nlinarith
    exact hdiag.mul_mul_conjTranspose_same (V : Op n)
  have hdens : WildeQIT.IsDensityOperator ((c : ℂ) • (1 : Op n) + (t : ℂ) • A) := by
    refine ⟨hpsd, ?_⟩
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr, Matrix.trace_one]
    simp [hc]
  have hdens0 : WildeQIT.IsDensityOperator ((c : ℂ) • (1 : Op n)) := by
    refine ⟨?_, ?_⟩
    · have := (Matrix.PosSemidef.one (n := Bits n) (R := ℂ)).smul (a := (c : ℂ)) (Complex.zero_le_real.2 hcpos.le)
      exact this
    · rw [Matrix.trace_smul, Matrix.trace_one]
      simp [hc]
  have hneq : ((c : ℂ) • (1 : Op n) + (t : ℂ) • A) ≠ (c : ℂ) • (1 : Op n) := by
    intro h
    have : (t : ℂ) • A = 0 := by simpa using h
    rcases smul_eq_zero.1 this with h1 | h1
    · exact htpos.ne' (by exact_mod_cast h1)
    · exact hne h1
  obtain ⟨i, hi, b, hb⟩ := hE _ _ hdens hdens0 hneq
  apply hb
  rw [diag_add, diag_smul, diag_smul, hd i hi b, diag_one]
  simp

lemma meas_ker (hE : TomographicallyComplete E) (X : Op n) (h : measChannel E X = 0) : X = 0 := by
  have h1 := trace_mul_meas E (star X) X
  rw [h] at h1
  simp only [Matrix.mul_zero, Matrix.trace_zero, diag_conj] at h1
  have h2 : ∀ i b, (E.w.prob i : ℂ) * diagEntry E i X b * star (diagEntry E i X b)
      = ((E.w.prob i * Complex.normSq (diagEntry E i X b) : ℝ) : ℂ) := by
    intro i b
    rw [mul_assoc, Complex.star_def, Complex.mul_conj]
    push_cast; ring
  simp_rw [h2] at h1
  have h3 : ∑ i, ∑ b, E.w.prob i * Complex.normSq (diagEntry E i X b) = 0 := by
    exact_mod_cast h1.symm
  have h4 : ∀ i, ∑ b, E.w.prob i * Complex.normSq (diagEntry E i X b) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (E.w.nonneg i) (Complex.normSq_nonneg _))).1 h3 i (Finset.mem_univ _)
  have h5 : ∀ i b, E.w.prob i * Complex.normSq (diagEntry E i X b) = 0 := by
    intro i b
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      mul_nonneg (E.w.nonneg i) (Complex.normSq_nonneg _))).1 (h4 i) b (Finset.mem_univ _)
  have hd : ∀ i, 0 < E.w.prob i → ∀ b, diagEntry E i X b = 0 := by
    intro i hi b
    have := h5 i b
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hi.ne'
    · exact Complex.normSq_eq_zero.1 h
  -- hermitian parts
  set A : Op n := (1/2 : ℂ) • (X + star X) with hA
  set B : Op n := (-Complex.I/2 : ℂ) • (X - star X) with hB
  have hAh : A.IsHermitian := by
    show star A = A
    simp only [hA, star_smul, star_add, star_star]
    simp [add_comm]
  have hBh : B.IsHermitian := by
    show star B = B
    simp only [hB, star_smul, star_sub, star_star]
    have : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
      simp [Complex.star_def, neg_div]
    rw [this]
    module
  have hAd : ∀ i, 0 < E.w.prob i → ∀ b, diagEntry E i A b = 0 := by
    intro i hi b
    simp [hA, diag_smul, diag_add, diag_conj, hd i hi b]
  have hBd : ∀ i, 0 < E.w.prob i → ∀ b, diagEntry E i B b = 0 := by
    intro i hi b
    simp [hB, diag_smul, diag_sub, diag_conj, hd i hi b]
  have hA0 := herm_zero E hE hAh hAd
  have hB0 := herm_zero E hE hBh hBd
  have : X = A + Complex.I • B := by
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    simp only [hA, hB, smul_smul, hI]
    module
  rw [this, hA0, hB0]; simp

lemma meas_unit (hE : TomographicallyComplete E) : IsUnit (measChannel E) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun X h => meas_ker E hE X h

lemma meas_inv (hE : TomographicallyComplete E) (Y : Op n) :
    measChannel E (measChannelInv E Y) = Y := by
  have := Ring.mul_inverse_cancel _ (meas_unit E hE)
  have h2 := congrArg (fun f : Module.End ℂ (Op n) => f Y) this
  simpa [measChannelInv] using h2

lemma inv_meas (hE : TomographicallyComplete E) (X : Op n) :
    measChannelInv E (measChannel E X) = X := by
  have := Ring.inverse_mul_cancel _ (meas_unit E hE)
  have h2 := congrArg (fun f : Module.End ℂ (Op n) => f X) this
  simpa [measChannelInv] using h2

lemma inv_star (hE : TomographicallyComplete E) (Y : Op n) :
    measChannelInv E (star Y) = star (measChannelInv E Y) := by
  have h1 : measChannel E (star (measChannelInv E Y)) = star Y := by
    rw [meas_star, meas_inv E hE]
  rw [← h1, inv_meas E hE]

lemma meas_one : measChannel E (1 : Op n) = 1 := by
  rw [meas_apply]
  simp_rw [diag_one, mul_one, ← Finset.smul_sum, rotProj_sum]
  have h1 : ∑ i, (E.w.prob i : ℂ) = 1 := by exact_mod_cast E.w.sum_eq_one
  simp [← Finset.sum_smul, E.w.sum_eq_one]

lemma inv_one (hE : TomographicallyComplete E) : measChannelInv E (1 : Op n) = 1 := by
  conv_lhs => rw [← meas_one E]
  exact inv_meas E hE 1

lemma trace_inv (hE : TomographicallyComplete E) (Y : Op n) :
    (measChannelInv E Y).trace = Y.trace := by
  conv_rhs => rw [← meas_inv E hE Y]
  rw [trace_meas]

lemma trace_mul_inv_symm (hE : TomographicallyComplete E) (X Y : Op n) :
    (X * measChannelInv E Y).trace = (measChannelInv E X * Y).trace := by
  have h1 : (X * measChannelInv E Y).trace = (measChannelInv E Y * X).trace := Matrix.trace_mul_comm _ _
  have e1 : X = measChannel E (measChannelInv E X) := (meas_inv E hE X).symm
  have e2 : Y = measChannel E (measChannelInv E Y) := (meas_inv E hE Y).symm
  rw [h1]
  conv_lhs => rw [e1]
  conv_rhs => rw [e2]
  rw [trace_mul_meas, trace_mul_meas]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma est_eq (hE : TomographicallyComplete E) (O : Op n) (ω : ι × Bits n) :
    snapEstimate E O ω = (diagEntry E ω.1 (measChannelInv E O) ω.2).re := by
  unfold snapEstimate shadow
  rw [trace_mul_inv_symm E hE, trace_mul_rotProj]

section moments
variable {E}
variable {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ)
include hρ

lemma dρ_nonneg (i : ι) (b : Bits n) : 0 ≤ diagEntry E i ρ b := diag_nonneg_of_psd E i ρ hρ.1 b

lemma dρ_re_nonneg (i : ι) (b : Bits n) : 0 ≤ (diagEntry E i ρ b).re :=
  (Complex.nonneg_iff.1 (dρ_nonneg hρ i b)).1

lemma dρ_im (i : ι) (b : Bits n) : (diagEntry E i ρ b).im = 0 :=
  (Complex.nonneg_iff.1 (dρ_nonneg hρ i b)).2.symm

lemma dρ_eq (i : ι) (b : Bits n) : ((diagEntry E i ρ b).re : ℂ) = diagEntry E i ρ b :=
  Complex.ext (by simp) (by simp [dρ_im hρ])

lemma snapProb_nonneg (ω : ι × Bits n) : 0 ≤ snapProb E ρ ω :=
  mul_nonneg (E.w.nonneg _) (dρ_re_nonneg hρ _ _)

lemma sum_d_re (i : ι) : ∑ b, (diagEntry E i ρ b).re = 1 := by
  have := congrArg Complex.re (diag_sum E i ρ)
  rw [hρ.2] at this
  simpa [Complex.re_sum] using this

lemma snapProb_sum : ∑ ω, snapProb E ρ ω = 1 := by
  unfold snapProb
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_d_re hρ, mul_one]
  exact E.w.sum_eq_one

lemma sum_snap_smul_rotProj : ∑ ω : ι × Bits n, (snapProb E ρ ω : ℂ) • rotProj E ω.1 ω.2
    = measChannel E ρ := by
  rw [meas_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  unfold snapProb
  push_cast
  rw [dρ_eq hρ]

lemma snapMean_eq (hE : TomographicallyComplete E) (O : Op n) :
    snapMean E ρ O = (O * ρ).trace.re := by
  have h1 : ∑ ω : ι × Bits n, (snapProb E ρ ω : ℂ) * (O * shadow E ω).trace
      = (O * ρ).trace := by
    have : ∑ ω : ι × Bits n, (snapProb E ρ ω : ℂ) • shadow E ω = ρ := by
      have h2 : ∑ ω : ι × Bits n, (snapProb E ρ ω : ℂ) • shadow E ω
          = measChannelInv E (∑ ω : ι × Bits n, (snapProb E ρ ω : ℂ) • rotProj E ω.1 ω.2) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [map_smul]; rfl
      rw [h2, sum_snap_smul_rotProj hρ, inv_meas E hE]
    calc _ = (O * ∑ ω : ι × Bits n, (snapProb E ρ ω : ℂ) • shadow E ω).trace := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = _ := by rw [this]
  have := congrArg Complex.re h1
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at this
  unfold snapMean snapEstimate
  exact this
end moments

lemma traceless_herm {O : Op n} (hO : O.IsHermitian) : (traceless O).IsHermitian := by
  show star (traceless O) = traceless O
  have h1 : star O = O := hO
  have h2 : star (O.trace / (2:ℂ)^n) = O.trace / (2:ℂ)^n := by
    rw [star_div₀, star_pow]
    have : star O.trace = O.trace := by
      rw [← Matrix.trace_conjTranspose]; exact congrArg Matrix.trace hO
    simp [this]
  unfold traceless
  rw [star_sub, star_smul, h2, star_one, h1]

lemma est_traceless (hE : TomographicallyComplete E) (O : Op n) (ω : ι × Bits n) :
    snapEstimate E O ω = snapEstimate E (traceless O) ω + (O.trace / (2:ℂ)^n).re := by
  have hO : O = traceless O + (O.trace / (2:ℂ)^n) • (1 : Op n) := by
    unfold traceless; abel
  rw [est_eq E hE, est_eq E hE]
  conv_lhs => rw [hO]
  rw [map_add, map_smul, inv_one E hE, diag_add, diag_smul, diag_one]
  simp

section moments2
variable {E}
variable {ρ : Op n} (hρ : WildeQIT.IsDensityOperator ρ)
include hρ

lemma snapVar_traceless (hE : TomographicallyComplete E) (O : Op n) :
    snapVar E ρ O = snapVar E ρ (traceless O) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (O.trace / (2:ℂ)^n).re := ⟨_, rfl⟩
  have hest : ∀ ω, snapEstimate E O ω = snapEstimate E (traceless O) ω + a := by
    intro ω; rw [est_traceless E hE O ω, ha]
  have hm : snapMean E ρ O = snapMean E ρ (traceless O) + a := by
    unfold snapMean
    simp_rw [hest, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, snapProb_sum hρ, one_mul]
  unfold snapVar
  rw [hm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [hest]; ring_nf

lemma snapVar_le_second (O : Op n) :
    snapVar E ρ O ≤ ∑ ω, snapProb E ρ ω * (snapEstimate E O ω) ^ 2 := by
  have h1 : snapVar E ρ O = ∑ ω, snapProb E ρ ω * (snapEstimate E O ω) ^ 2 - (snapMean E ρ O) ^ 2 := by
    have e1 : snapVar E ρ O = ∑ ω, (snapProb E ρ ω * (snapEstimate E O ω) ^ 2
        - 2 * snapMean E ρ O * (snapProb E ρ ω * snapEstimate E O ω)
        + (snapMean E ρ O) ^ 2 * snapProb E ρ ω) := by
      unfold snapVar
      exact Finset.sum_congr rfl fun ω _ => by ring
    have e2 : ∑ ω, snapProb E ρ ω * snapEstimate E O ω = snapMean E ρ O := rfl
    rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      e2, snapProb_sum hρ]
    ring
  rw [h1]; nlinarith [sq_nonneg (snapMean E ρ O)]

lemma second_le_shadow (hE : TomographicallyComplete E) {O : Op n} (hO : O.IsHermitian) :
    ∑ ω, snapProb E ρ ω * (snapEstimate E (traceless O) ω) ^ 2 ≤ shadowNorm E (traceless O) ^ 2 := by
  set O' := traceless O with hO'
  have hO'h : O'.IsHermitian := traceless_herm hO
  have hd'im : ∀ i b, (diagEntry E i (measChannelInv E O') b).im = 0 := by
    intro i b
    have h1 : star (diagEntry E i (measChannelInv E O') b) = diagEntry E i (measChannelInv E O') b := by
      rw [← diag_conj, ← inv_star E hE, show star O' = O' from hO'h]
    exact Complex.conj_eq_iff_im.1 h1
  set F : {σ : Op n // WildeQIT.IsDensityOperator σ} → ℝ := fun σ =>
    ∑ i, E.w.prob i * ∑ b, (diagEntry E i σ.1 b).re * ((diagEntry E i (measChannelInv E O') b) ^ 2).re with hF
  have hsq : ∀ i b, ((diagEntry E i (measChannelInv E O') b) ^ 2).re = ((diagEntry E i (measChannelInv E O') b).re) ^ 2 := by
    intro i b
    rw [pow_two, Complex.mul_re, hd'im]; ring
  have hbdd : BddAbove (Set.range F) := by
    refine ⟨∑ i, ∑ b, |((diagEntry E i (measChannelInv E O') b) ^ 2).re|, ?_⟩
    rintro _ ⟨σ, rfl⟩
    simp only [hF]
    calc ∑ i, E.w.prob i * ∑ b, (diagEntry E i σ.1 b).re * ((diagEntry E i (measChannelInv E O') b) ^ 2).re
        ≤ ∑ i, 1 * ∑ b, |((diagEntry E i (measChannelInv E O') b) ^ 2).re| := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hw0 := E.w.nonneg i
          have hw1 := E.w.prob_le_one i
          have hs : ∑ b, (diagEntry E i σ.1 b).re * ((diagEntry E i (measChannelInv E O') b) ^ 2).re
              ≤ ∑ b, |((diagEntry E i (measChannelInv E O') b) ^ 2).re| := by
            refine Finset.sum_le_sum fun b _ => ?_
            have h0 := dρ_re_nonneg (E := E) σ.2 i b
            have h1 : (diagEntry E i σ.1 b).re ≤ 1 := by
              rw [← sum_d_re (E := E) σ.2 i]
              exact Finset.single_le_sum (f := fun b => (diagEntry E i σ.1 b).re)
                (fun b _ => dρ_re_nonneg (E := E) σ.2 i b) (Finset.mem_univ b)
            calc _ ≤ (diagEntry E i σ.1 b).re * |((diagEntry E i (measChannelInv E O') b) ^ 2).re| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) h0
              _ ≤ 1 * |((diagEntry E i (measChannelInv E O') b) ^ 2).re| :=
                  mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
              _ = _ := one_mul _
          have hnn : 0 ≤ ∑ b, |((diagEntry E i (measChannelInv E O') b) ^ 2).re| :=
            Finset.sum_nonneg fun b _ => abs_nonneg _
          calc E.w.prob i * _ ≤ E.w.prob i * ∑ b, |((diagEntry E i (measChannelInv E O') b) ^ 2).re| :=
                mul_le_mul_of_nonneg_left hs hw0
            _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hw1 hnn
      _ = _ := by simp
  have hρF : ∑ ω, snapProb E ρ ω * (snapEstimate E O' ω) ^ 2 = F ⟨ρ, hρ⟩ := by
    simp only [hF]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold snapProb
    rw [est_eq E hE, hsq]
    ring
  have hle : F ⟨ρ, hρ⟩ ≤ ⨆ σ : {σ : Op n // WildeQIT.IsDensityOperator σ}, F σ := le_ciSup hbdd _
  have hnn : 0 ≤ ⨆ σ : {σ : Op n // WildeQIT.IsDensityOperator σ}, F σ := by
    refine le_trans ?_ hle
    rw [← hρF]
    exact Finset.sum_nonneg fun ω _ => mul_nonneg (snapProb_nonneg hρ ω) (sq_nonneg _)
  unfold shadowNorm
  rw [Real.sq_sqrt hnn, ← hρF] at *
  rw [← hρF] at hle
  exact hle

end moments2
end ClassicalShadow.Linear

open MeasureTheory ProbabilityTheory ClassicalShadow.Linear

theorem card_filter_eq_countP {K : ℕ} (x : Fin K → ℝ) (p : ℝ → Prop) [DecidablePred p] :
  (Finset.univ.filter (fun k => p (x k))).card = (List.ofFn x).countP (fun a => decide (p a)) := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ← ih (fun i => x i.succ)]
    rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
    simp [add_comm]

theorem median_bad {K : ℕ} (x : Fin K → ℝ) (μ ε : ℝ) (hK : 1 ≤ K)
    (h : ε ≤ |median x - μ|) :
    K ≤ 2 * (Finset.univ.filter (fun k => ε ≤ |x k - μ|)).card := by
  set L := (List.ofFn x).mergeSort (fun a b => decide (a ≤ b)) with hL
  have hperm : L.Perm (List.ofFn x) := List.mergeSort_perm _ _
  have hlen : L.length = K := by rw [hperm.length_eq]; simp
  have hsort : L.Pairwise (fun a b => a ≤ b) := by
    have := List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (by intro a b c; simp; exact le_trans) (by intro a b; simp; exact le_total a b) (List.ofFn x)
    simpa using this
  set m := (K - 1) / 2 with hm
  have hmK : m < L.length := by rw [hlen]; omega
  have hmed : median x = L[m] := by
    unfold median
    rw [List.getD_eq_getElem _ _ hmK]
  have hcount : (Finset.univ.filter (fun k => ε ≤ |x k - μ|)).card = L.countP (fun a => decide (ε ≤ |a - μ|)) := by
    rw [hperm.countP_eq]
    exact card_filter_eq_countP x (fun a => ε ≤ |a - μ|)
  have hge : ∀ i (hi : m + i < L.length), L[m] ≤ L[m + i] := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · exact (List.pairwise_iff_getElem.1 hsort m (m+i) hmK hi (by omega))
  have hle : ∀ i (hi : i < L.length), i ≤ m → L[i] ≤ L[m] := by
    intro i hi him
    rcases him.lt_or_eq with hlt | rfl
    · exact (List.pairwise_iff_getElem.1 hsort i m hi hmK hlt)
    · exact le_rfl
  rw [hcount]
  rw [hmed] at h
  rcases le_abs'.1 h with h1 | h1
  · -- L[m] ≤ μ - ε
    have : (L.take (m+1)).countP (fun a => decide (ε ≤ |a - μ|)) = m + 1 := by
      have h2 : (L.take (m+1)).countP (fun a => decide (ε ≤ |a - μ|)) = (L.take (m+1)).length := by
        rw [List.countP_eq_length]
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
        simp only [List.length_take, lt_min_iff] at hi
        rw [List.getElem_take]
        have := hle i hi.2 (by omega)
        simp only [decide_eq_true_eq]
        rw [le_abs']; left; linarith
      rw [h2]; simp; omega
    have := ((List.take_sublist (m+1) L).countP_le (p := fun a => decide (ε ≤ |a - μ|)))
    omega
  · have : (L.drop m).countP (fun a => decide (ε ≤ |a - μ|)) = K - m := by
      have h2 : (L.drop m).countP (fun a => decide (ε ≤ |a - μ|)) = (L.drop m).length := by
        rw [List.countP_eq_length]
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
        simp only [List.length_drop] at hi
        rw [List.getElem_drop]
        have := hge i (by omega)
        simp only [decide_eq_true_eq]
        rw [le_abs']; right; linarith
      rw [h2]; simp [hlen]
    have := ((List.drop_sublist m L).countP_le (p := fun a => decide (ε ≤ |a - μ|)))
    omega

theorem block_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K N : ℕ} (Xs : Fin K → Fin N → Ω → ℝ) (hmeas : ∀ k j, Measurable (Xs k j))
    (hind : iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (B : Fin K → Set Ω)
    (hB : ∀ k, MeasurableSet[⨆ j, MeasurableSpace.comap (Xs k j) inferInstance] (B k))
    (S : Finset (Fin K)) : P (⋂ k ∈ S, B k) = ∏ k ∈ S, P (B k) := by
  have hI := hind.iIndep
  have hle : ∀ p : Fin K × Fin N, MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ) ≤ mΩ := by
    intro p
    exact (hmeas p.1 p.2).comap_le
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hind2 := indep_iSup_of_disjoint hle hI (S := {p : Fin K × Fin N | p.1 = a})
      (T := {p | p.1 ∈ S}) (by
        rw [Set.disjoint_left]; intro p hp hp'; simp at hp hp'; exact ha (hp ▸ hp'))
    have h1 : MeasurableSet[⨆ p ∈ {p : Fin K × Fin N | p.1 = a}, MeasurableSpace.comap (Xs p.1 p.2) inferInstance] (B a) := by
      have hh : (⨆ j, MeasurableSpace.comap (Xs a j) (inferInstance : MeasurableSpace ℝ)) ≤ ⨆ p ∈ {p : Fin K × Fin N | p.1 = a}, MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ) := by
        refine iSup_le fun j => ?_
        exact le_iSup₂ (f := fun (p : Fin K × Fin N) (_ : p ∈ {p : Fin K × Fin N | p.1 = a}) => MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ)) (a, j) (by simp)
      exact hh _ (hB a)
    have h2 : MeasurableSet[⨆ p ∈ {p : Fin K × Fin N | p.1 ∈ S}, MeasurableSpace.comap (Xs p.1 p.2) inferInstance] (⋂ k ∈ S, B k) := by
      refine @MeasurableSet.biInter _ _ (⨆ p ∈ {p : Fin K × Fin N | p.1 ∈ S}, MeasurableSpace.comap (Xs p.1 p.2) inferInstance) _ _ S.countable_toSet fun k hk => ?_
      have hh : (⨆ j, MeasurableSpace.comap (Xs k j) (inferInstance : MeasurableSpace ℝ)) ≤ ⨆ p ∈ {p : Fin K × Fin N | p.1 ∈ S}, MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ) := by
        refine iSup_le fun j => ?_
        exact le_iSup₂ (f := fun (p : Fin K × Fin N) (_ : p ∈ {p : Fin K × Fin N | p.1 ∈ S}) => MeasurableSpace.comap (Xs p.1 p.2) (inferInstance : MeasurableSpace ℝ)) (k, j) (by simpa using hk)
      exact hh _ (hB k)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha, ← ih]
    exact (Indep_iff _ _ _).1 hind2 _ _ h1 h2

theorem batch_cheb {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (X : Ω₀ → ℝ) (hX : MemLp X 2 P₀)
    {K N : ℕ} (hN1 : 1 ≤ N) (Xs : Fin K → Fin N → Ω → ℝ)
    (hind : iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (hid : ∀ k j, IdentDistrib (Xs k j) X P P₀)
    (ε : ℝ) (hε : 0 < ε) (hN : 34 * variance X P₀ / ε ^ 2 ≤ N) (k : Fin K) :
    P.real {ω | ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - ∫ x, X x ∂P₀|} ≤ 1 / 34 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : ∀ j, MemLp (Xs k j) 2 P := fun j => (hid k j).symm.memLp_snd hX
  have hsum : MemLp (∑ j, Xs k j) 2 P := memLp_finset_sum' _ (fun j _ => hmem j)
  have hY : MemLp (fun ω => (1 / (N : ℝ)) * ∑ j, Xs k j ω) 2 P := by
    have := hsum.const_mul (1 / (N : ℝ))
    refine this.ae_eq ?_ 
    exact Filter.Eventually.of_forall (fun ω => by simp)
  have hmean : ∫ ω, (1 / (N : ℝ)) * ∑ j, Xs k j ω ∂P = ∫ x, X x ∂P₀ := by
    rw [integral_const_mul, integral_finset_sum]
    · simp_rw [(hid k _).integral_eq]
      simp
      field_simp
    · intro j _; exact (hmem j).integrable (by norm_num)
  have hvar : variance (fun ω => (1 / (N : ℝ)) * ∑ j, Xs k j ω) P = variance X P₀ / N := by
    rw [variance_const_mul]
    have : (fun ω => ∑ j, Xs k j ω) = ∑ j, Xs k j := by ext ω; simp
    rw [this, IndepFun.variance_sum (fun j _ => hmem j)]
    · simp_rw [(hid k _).variance_eq]
      simp
      field_simp
    · intro i _ j _ hij
      exact hind.indepFun (i := (k, i)) (j := (k, j)) (by simpa using hij)
  have hcheb := meas_ge_le_variance_div_sq hY hε
  rw [hmean, hvar] at hcheb
  have h34 : variance X P₀ / N / ε ^ 2 ≤ 1 / 34 := by
    rw [div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hN
    nlinarith
  have hle : P.real {ω | ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - ∫ x, X x ∂P₀|} ≤ variance X P₀ / N / ε ^ 2 := by
    unfold Measure.real
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (div_nonneg (variance_nonneg _ _) hNpos.le) (sq_nonneg _)) hcheb
  linarith

theorem block_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {K N : ℕ} (Xs : Fin K → Fin N → Ω → ℝ)
    (c : ℝ) (ε : ℝ) (k : Fin K) :
    MeasurableSet[⨆ j, MeasurableSpace.comap (Xs k j) inferInstance]
      {ω | ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - c|} := by
  letI : MeasurableSpace Ω := ⨆ j, MeasurableSpace.comap (Xs k j) inferInstance
  have hj : ∀ j, Measurable (Xs k j) := fun j =>
    Measurable.of_comap_le (le_iSup (fun j => MeasurableSpace.comap (Xs k j) (inferInstance : MeasurableSpace ℝ)) j)
  have : Measurable (fun ω => |(1 / (N : ℝ)) * ∑ j, Xs k j ω - c|) :=
    continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ => hj j)).sub measurable_const)
  exact measurableSet_le measurable_const this

theorem comb_bound (K : ℕ) (hK : 1 ≤ K) (q : Fin K → ℝ) (hq0 : ∀ k, 0 ≤ q k) (hq : ∀ k, q k ≤ 1/34) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), ∏ k ∈ S, q k
      ≤ 2 * Real.exp (-(K : ℝ) / 2) := by
  have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card),
      ∏ k ∈ S, q k ≤ (1/34 : ℝ) ^ ((K : ℝ) / 2) := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    calc ∏ k ∈ S, q k ≤ ∏ k ∈ S, (1/34 : ℝ) := Finset.prod_le_prod (fun k _ => hq0 k) (fun k _ => hq k)
      _ = (1/34 : ℝ) ^ S.card := by simp
      _ = (1/34 : ℝ) ^ ((S.card : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (1/34 : ℝ) ^ ((K : ℝ) / 2) := by
        apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        have : (K : ℝ) ≤ 2 * S.card := by exact_mod_cast hS
        linarith
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  have hcard : (Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card)).card ≤ 2 ^ K := by
    calc _ ≤ (Finset.univ : Finset (Finset (Fin K))).card := Finset.card_filter_le _ _
      _ = 2 ^ K := by simp
  have h2 : ((2:ℝ) ^ K) * (1/34 : ℝ) ^ ((K : ℝ) / 2) ≤ Real.exp (-(K : ℝ) / 2) := by
    have e4 : ((2:ℝ) ^ K) = (4 : ℝ) ^ ((K : ℝ) / 2) := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      rw [show (2:ℝ) * ((K : ℝ) / 2) = (K : ℕ) by ring, Real.rpow_natCast]
    rw [e4, ← Real.mul_rpow (by norm_num) (by norm_num)]
    have : Real.exp (-(K : ℝ) / 2) = (Real.exp (-1)) ^ ((K : ℝ) / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [this]
    apply Real.rpow_le_rpow (by norm_num) _ (by positivity)
    have := Real.exp_one_lt_d9
    rw [Real.exp_neg]
    rw [show (4:ℝ) * (1/34) = 2/17 by norm_num, le_inv_comm₀ (by norm_num) (by positivity)]
    · linarith
  have h3 : (0:ℝ) ≤ (1/34 : ℝ) ^ ((K : ℝ) / 2) := by positivity
  calc _ ≤ ((2:ℝ) ^ K) * (1/34 : ℝ) ^ ((K : ℝ) / 2) := by
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ h3
        exact_mod_cast hcard
    _ ≤ Real.exp (-(K : ℝ) / 2) := h2
    _ ≤ _ := by linarith [Real.exp_pos (-(K : ℝ) / 2)]

theorem mom_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (X : Ω₀ → ℝ) (hX : MemLp X 2 P₀)
    {K N : ℕ} (hN1 : 1 ≤ N) (Xs : Fin K → Fin N → Ω → ℝ) (hmeas : ∀ k j, Measurable (Xs k j))
    (hind : iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (hid : ∀ k j, IdentDistrib (Xs k j) X P P₀)
    (ε : ℝ) (hε : 0 < ε) (hN : 34 * variance X P₀ / ε ^ 2 ≤ N) :
    P.real {ω | ε ≤ |ClassicalShadow.Linear.median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|}
      ≤ 2 * Real.exp (-(K : ℝ) / 2) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine measureReal_le_one.trans ?_
    simp
  set μ := ∫ x, X x ∂P₀ with hμ
  set B : Fin K → Set Ω := fun k => {ω | ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - μ|} with hB
  have hsub : {ω | ε ≤ |ClassicalShadow.Linear.median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - μ|} ⊆
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), ⋂ k ∈ S, B k := by
    intro ω hω
    have := median_bad (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) μ ε hK hω
    refine Set.mem_iUnion₂.2 ⟨Finset.univ.filter (fun k => ε ≤ |(1 / (N : ℝ)) * ∑ j, Xs k j ω - μ|), ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
    · exact Set.mem_iInter₂.2 fun k hk => (Finset.mem_filter.1 hk).2
  have hBm : ∀ k, MeasurableSet (B k) := by
    intro k
    have hm := fun j => hmeas k j
    have : Measurable (fun ω => |(1 / (N : ℝ)) * ∑ j, Xs k j ω - μ|) :=
      continuous_abs.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum _ fun j _ => hm j)).sub measurable_const)
    exact measurableSet_le measurable_const this
  have hq : ∀ k, P.real (B k) ≤ 1 / 34 := fun k =>
    batch_cheb P P₀ X hX hN1 Xs hind hid ε hε hN k
  have hprod : ∀ S : Finset (Fin K), P.real (⋂ k ∈ S, B k) = ∏ k ∈ S, P.real (B k) := by
    intro S
    unfold Measure.real
    rw [block_indep P Xs hmeas hind B (fun k => block_meas Xs μ ε k) S, ENNReal.toReal_prod]
  calc _ ≤ P.real (⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), ⋂ k ∈ S, B k) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), P.real (⋂ k ∈ S, B k) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => K ≤ 2 * S.card), ∏ k ∈ S, P.real (B k) := by
        simp_rw [hprod]
    _ ≤ _ := comb_bound K hK (fun k => P.real (B k)) (fun k => measureReal_nonneg) hq

theorem mom_thm {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure P₀]
    (X : Ω₀ → ℝ) (hX : MeasureTheory.MemLp X 2 P₀)
    {K N : ℕ} (hN1 : 1 ≤ N) (Xs : Fin K → Fin N → Ω → ℝ)
    (hind : ProbabilityTheory.iIndepFun (fun p : Fin K × Fin N => Xs p.1 p.2) P)
    (hid : ∀ k j, ProbabilityTheory.IdentDistrib (Xs k j) X P P₀)
    (ε : ℝ) (hε : 0 < ε) (hN : 34 * ProbabilityTheory.variance X P₀ / ε ^ 2 ≤ N) :
    P.real {ω | ε ≤ |median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|}
      ≤ 2 * Real.exp (-(K : ℝ) / 2) := by
  have hae : ∀ k j, ∃ f : Ω → ℝ, Measurable f ∧ Xs k j =ᵐ[P] f :=
    fun k j => (hid k j).aemeasurable_fst
  choose Xm hmeas heq using hae
  have hind' : iIndepFun (fun p : Fin K × Fin N => Xm p.1 p.2) P :=
    (iIndepFun_congr (fun p : Fin K × Fin N => heq p.1 p.2)).1 hind
  have hid' : ∀ k j, IdentDistrib (Xm k j) X P P₀ := fun k j =>
    ((IdentDistrib.of_ae_eq (hmeas k j).aemeasurable (heq k j).symm).trans (hid k j))
  have hall : ∀ᵐ ω ∂P, ∀ k j, Xs k j ω = Xm k j ω := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro j; exact heq k j
  have key := mom_meas P P₀ X hX hN1 Xm hmeas hind' hid' ε hε hN
  have : P.real {ω | ε ≤ |median (fun k => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|} =
      P.real {ω | ε ≤ |median (fun k => (1 / (N : ℝ)) * ∑ j, Xm k j ω) - ∫ x, X x ∂P₀|} := by
    apply measureReal_congr
    filter_upwards [hall] with ω hω
    have hfun : (fun k : Fin K => (1 / (N : ℝ)) * ∑ j, Xs k j ω) = (fun k : Fin K => (1 / (N : ℝ)) * ∑ j, Xm k j ω) := by
      funext k; simp only [hω]
    show (ε ≤ |median (fun k : Fin K => (1 / (N : ℝ)) * ∑ j, Xs k j ω) - ∫ x, X x ∂P₀|) = (ε ≤ |median (fun k : Fin K => (1 / (N : ℝ)) * ∑ j, Xm k j ω) - ∫ x, X x ∂P₀|)
    rw [hfun]
  rw [this]; exact key

theorem mom_fin {α : Type} [Fintype α] (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (f : α → ℝ) {K N : ℕ} (hN1 : 1 ≤ N) (ε : ℝ) (hε : 0 < ε)
    (hN : 34 * (∑ a, p a * (f a - ∑ a, p a * f a) ^ 2) / ε ^ 2 ≤ N) :
    ∑ ω : Fin K → Fin N → α,
      (if ε ≤ |median (fun k => (1 / (N : ℝ)) * ∑ j, f (ω k j)) - ∑ a, p a * f a|
        then ∏ k, ∏ j, p (ω k j) else 0) ≤ 2 * Real.exp (-(K : ℝ) / 2) := by
  letI : MeasurableSpace α := ⊤
  haveI : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let P₀ : Measure α := ∑ a, ENNReal.ofReal (p a) • Measure.dirac a
  have hP₀ : IsProbabilityMeasure P₀ := by
    constructor
    simp only [P₀, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp0 a), hp1]; simp
  have hint : ∀ g : α → ℝ, ∫ a, g a ∂P₀ = ∑ a, p a * g a := by
    intro g
    simp only [P₀]
    rw [integral_finset_sum_measure]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_smul_measure, integral_dirac]
      simp [ENNReal.toReal_ofReal (hp0 a)]
    · intro a _
      exact (integrable_dirac (by simp)).smul_measure (by simp)
  haveI := hP₀
  let P : Measure (Fin K × Fin N → α) := Measure.pi (fun _ => P₀)
  have hmeasf : Measurable f := measurable_of_countable f
  have hmemf : MemLp f 2 P₀ := by
    refine MemLp.of_bound (hmeasf.aestronglyMeasurable) (∑ a, |f a|) (Filter.Eventually.of_forall fun a => ?_)
    simpa using Finset.single_le_sum (f := fun a => |f a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
  have hmean : ∫ x, f x ∂P₀ = ∑ a, p a * f a := hint f
  have hvar : variance f P₀ = ∑ a, p a * (f a - ∑ a, p a * f a) ^ 2 := by
    rw [variance_eq_integral hmeasf.aemeasurable, hmean]
    exact hint (fun a => (f a - ∑ a, p a * f a) ^ 2)
  have hind : iIndepFun (fun (q : Fin K × Fin N) (a : Fin K × Fin N → α) => f (a q)) P :=
    iIndepFun_pi (X := fun _ => f) (μ := fun _ => P₀) (fun _ => hmeasf.aemeasurable)
  have hid : ∀ k j, IdentDistrib (fun a : Fin K × Fin N → α => f (a (k, j))) f P P₀ := by
    intro k j
    refine ⟨(measurable_of_countable _).aemeasurable, hmeasf.aemeasurable, ?_⟩
    have := (measurePreserving_eval (fun _ : Fin K × Fin N => P₀) (k, j)).map_eq
    rw [← this, Measure.map_map hmeasf (measurable_of_countable _)]
    rfl
  have key := mom_thm P P₀ f hmemf hN1 (fun k j a => f (a (k, j))) hind hid ε hε (by rw [hvar]; exact hN)
  rw [hmean] at key
  have hsing : ∀ x, P₀ {x} = ENNReal.ofReal (p x) := by
    intro x
    simp only [P₀, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_apply, Set.mem_singleton_iff,
      Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ x]
    simp
  have hPreal : ∀ S : Set (Fin K × Fin N → α), P.real S = ∑ a, if a ∈ S then ∏ q, p (a q) else 0 := by
    intro S
    have hS : S = ↑(Finset.univ.filter (fun a => a ∈ S)) := by ext a; simp
    unfold Measure.real
    conv_lhs => rw [hS]
    haveI : MeasurableSingletonClass (Fin K × Fin N → α) := inferInstance
    rw [← sum_measure_singleton (μ := P), ENNReal.toReal_sum (fun a _ => measure_ne_top _ _), ← Finset.sum_filter]
    refine Finset.sum_congr (by ext; simp) fun a _ => ?_
    show (Measure.pi (fun _ => P₀) {a}).toReal = _
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
    simp only [hsing, ENNReal.toReal_ofReal (hp0 _)]
  rw [hPreal] at key
  refine le_of_eq_of_le ?_ key
  symm
  rw [← (Equiv.curry (Fin K) (Fin N) α).sum_comp]
  refine Fintype.sum_congr _ _ fun a => ?_
  simp only [Set.mem_setOf_eq, Equiv.curry_apply, Function.curry, Fintype.prod_prod_type]

theorem pfb {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hE : TomographicallyComplete E) (ρ : Op n) (hρ : WildeQIT.IsDensityOperator ρ)
    {M : ℕ} (hM : 1 ≤ M) (O : Fin M → Op n) (hO : ∀ i, (O i).IsHermitian)
    (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1)
    (K N : ℕ) (hK : 2 * Real.log (2 * M / δ) ≤ K) (hN1 : 1 ≤ N)
    (hN : ∀ i, 34 / ε ^ 2 * shadowNorm E (traceless (O i)) ^ 2 ≤ N) :
    ∀ i, sampleProb (K := K) (N := N) E ρ
      (fun ω => ε ≤ |momEstimate E (O i) ω - ((O i) * ρ).trace.re|) ≤ δ / M 
:= by
  intro i
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hδ0 := hδ.1
  have hε0 := hε.1
  set Oi := O i with hOi
  set f := snapEstimate E Oi with hf
  have hvar : (∑ ω, snapProb E ρ ω * (f ω - ∑ a, snapProb E ρ a * f a) ^ 2) ≤ shadowNorm E (traceless Oi) ^ 2 := by
    have h1 : (∑ ω, snapProb E ρ ω * (f ω - ∑ a, snapProb E ρ a * f a) ^ 2) = snapVar E ρ Oi := rfl
    rw [h1, snapVar_traceless hρ hE Oi]
    exact (snapVar_le_second hρ _).trans (second_le_shadow hρ hE (hO i))
  have hNle : 34 * (∑ ω, snapProb E ρ ω * (f ω - ∑ a, snapProb E ρ a * f a) ^ 2) / ε ^ 2 ≤ N := by
    refine le_trans ?_ (hN i)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have key := mom_fin (K := K) (snapProb E ρ) (snapProb_nonneg hρ) (snapProb_sum hρ) f hN1 ε hε0 hNle
  have hmean : ∑ a, snapProb E ρ a * f a = (Oi * ρ).trace.re := snapMean_eq hρ hE Oi
  rw [hmean] at key
  have hexp : 2 * Real.exp (-(K : ℝ) / 2) ≤ δ / M := by
    have h1 : -(K : ℝ) / 2 ≤ -Real.log (2 * M / δ) := by linarith
    have h2 : Real.exp (-(K : ℝ) / 2) ≤ δ / (2 * M) := by
      calc Real.exp (-(K : ℝ) / 2) ≤ Real.exp (-Real.log (2 * M / δ)) := Real.exp_le_exp.2 h1
        _ = δ / (2 * M) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
    calc 2 * Real.exp (-(K : ℝ) / 2) ≤ 2 * (δ / (2 * M)) := by linarith
      _ = δ / M := by field_simp
  refine le_trans ?_ hexp
  refine le_trans (le_of_eq ?_) key
  unfold sampleProb momEstimate batchMean
  rfl


lemma sum_prod_snapProb {α : Type} [Fintype α] (p : α → ℝ) (hp : ∑ a, p a = 1) (K N : ℕ) :
    ∑ ω : Fin K → Fin N → α, ∏ k, ∏ j, p (ω k j) = 1 := by
  have h1 : ∀ k : Fin K, ∑ ω : Fin N → α, ∏ j, p (ω j) = 1 := by
    intro k
    have := Finset.prod_univ_sum (fun (_ : Fin N) => (Finset.univ : Finset α)) (fun _ a => p a)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [hp]
  have := Finset.prod_univ_sum (fun (_ : Fin K) => (Finset.univ : Finset (Fin N → α)))
    (fun _ (w : Fin N → α) => ∏ j, p (w j))
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_eq_one fun k _ => h1 k

theorem solution {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hE : TomographicallyComplete E) (ρ : Op n) (hρ : WildeQIT.IsDensityOperator ρ)
    {M : ℕ} (hM : 1 ≤ M) (O : Fin M → Op n) (hO : ∀ i, (O i).IsHermitian)
    (ε δ : ℝ) (hε : 0 < ε ∧ ε ≤ 1) (hδ : 0 < δ ∧ δ ≤ 1)
    (K N : ℕ) (hK : 2 * Real.log (2 * M / δ) ≤ K) (hN1 : 1 ≤ N)
    (hN : ∀ i, 34 / ε ^ 2 * shadowNorm E (traceless (O i)) ^ 2 ≤ N) :
    1 - δ ≤ sampleProb (K := K) (N := N) E ρ
      (fun ω => ∀ i, |momEstimate E (O i) ω - ((O i) * ρ).trace.re| ≤ ε) := by
  have hpf := pfb E hE ρ hρ hM O hO ε δ hε hδ K N hK hN1 hN
  have hw : ∀ ω : Fin K → Fin N → ι × Bits n, 0 ≤ ∏ k, ∏ j, snapProb E ρ (ω k j) := fun ω =>
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun j _ => snapProb_nonneg hρ _
  have htot := sum_prod_snapProb (snapProb E ρ) (snapProb_sum hρ) K N
  set A : (Fin K → Fin N → ι × Bits n) → Prop := fun ω => ∀ i, |momEstimate E (O i) ω - ((O i) * ρ).trace.re| ≤ ε with hA
  have hsplit : sampleProb (K := K) (N := N) E ρ A + sampleProb (K := K) (N := N) E ρ (fun ω => ¬ A ω) = 1 := by
    unfold sampleProb
    rw [← Finset.sum_add_distrib, ← htot]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : A ω <;> simp [h]
  have hunion : sampleProb (K := K) (N := N) E ρ (fun ω => ¬ A ω) ≤
      ∑ i : Fin M, sampleProb (K := K) (N := N) E ρ
        (fun ω => ε ≤ |momEstimate E (O i) ω - ((O i) * ρ).trace.re|) := by
    unfold sampleProb
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : A ω
    · simp only [h, not_true_eq_false, if_false]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hw ω]
    · simp only [h, not_false_eq_true, if_true]
      · have h' : ¬ ∀ i, |momEstimate E (O i) ω - ((O i) * ρ).trace.re| ≤ ε := h
        obtain ⟨i, hi⟩ := not_forall.1 h'
        have hi' : ε ≤ |momEstimate E (O i) ω - ((O i) * ρ).trace.re| := by
          have := not_le.1 hi; exact this.le
        calc ∏ k, ∏ j, snapProb E ρ (ω k j)
            = (if ε ≤ |momEstimate E (O i) ω - ((O i) * ρ).trace.re| then ∏ k, ∏ j, snapProb E ρ (ω k j) else 0) := by
              rw [if_pos hi']
          _ ≤ _ := Finset.single_le_sum (f := fun i => if ε ≤ |momEstimate E (O i) ω - ((O i) * ρ).trace.re| then ∏ k, ∏ j, snapProb E ρ (ω k j) else 0)
              (fun i _ => by split_ifs <;> simp [hw ω]) (Finset.mem_univ i)
  have hsum : ∑ i : Fin M, sampleProb (K := K) (N := N) E ρ
        (fun ω => ε ≤ |momEstimate E (O i) ω - ((O i) * ρ).trace.re|) ≤ δ := by
    calc _ ≤ ∑ i : Fin M, δ / M := Finset.sum_le_sum fun i _ => hpf i
      _ = δ := by
        have : (M : ℝ) ≠ 0 := by positivity
        simp [Finset.sum_const]; field_simp
  linarith
