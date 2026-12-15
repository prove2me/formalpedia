-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P11.minEntropy_spectral
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T01:34:48.377384+00:00
-- url     : https://prove2.me/submissions/c38577ac-b775-483c-96a1-4de1ed2e5fa0

import Definitions.hex_56.hex_5f.Def_QAlgorithms_Papers_Independent_Advance50_P11

open QAlgorithms
open QAlgorithms.Papers
open QAlgorithms.Papers.Independent
open QAlgorithms.Papers.Independent.Advance50
open QAlgorithms.Papers.Independent.Advance50.P11

noncomputable section


open QAlgorithms MeasureTheory

open scoped Matrix ComplexConjugate ComplexOrder Kronecker

open QAlgorithms.Papers.Independent.Support50.P21
  (conditionalMin conditionalMax hMin hMax largestEigenvalue)

open QAlgorithms.Papers.Independent.Dependency50.P35 (elog supportRank tr)

open QAlgorithms.Papers.Independent.Dependency50.P35 (maxRelative)

open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

open QAlgorithms.Papers.Independent.Information100.P07 (support)

open QAlgorithms.Papers.Independent.Gap20.P11 (IsLOCC marginalAR)

open QAlgorithms.Papers.Independent.Information100.P22 (bell mixed)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace MinEntropyAux


variable {B : Type} [Fintype B] [DecidableEq B]
variable (sigma : Matrix B B ℂ)

lemma spectrum_pos (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    ∀ x ∈ spectrum ℝ sigma, 0 < x := by
  have hdef : sigma.PosDef := (Matrix.PosSemidef.posDef_iff_isUnit hsigma.1).mpr hinv
  have hHerm : sigma.IsHermitian := hsigma.1.1
  intro x hx
  rw [hHerm.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hdef.eigenvalues_pos i

lemma sp_eq (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    supportPower sigma (-1/2) =
      cfc (fun x : ℝ => x ^ (-1 / 2 : ℝ)) sigma := by
  unfold supportPower
  apply cfc_congr
  intro x hx
  have hxpos := spectrum_pos sigma hsigma hinv x hx
  simp [hxpos.ne']

lemma cfc_predicate_star (f : ℝ → ℝ) (X : Matrix B B ℂ) :
    star (cfc f X) = cfc f X := by
  have := cfc_predicate (R := ℝ) (A := Matrix B B ℂ) f X
  exact this

lemma t_herm (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    star (supportPower sigma (-1/2)) = supportPower sigma (-1/2) := by
  rw [sp_eq sigma hsigma hinv]
  exact cfc_predicate_star (fun x : ℝ => x ^ (-1 / 2 : ℝ)) sigma

lemma t_sigma_mul (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    supportPower sigma (-1/2) * sigma * supportPower sigma (-1/2) = 1 := by
  rw [sp_eq sigma hsigma hinv]
  set g : ℝ → ℝ := fun x => x ^ (-1 / 2 : ℝ) with hgdef
  have hHerm : sigma.IsHermitian := hsigma.1.1
  have hsig' : cfc (fun x : ℝ => x) sigma = sigma := cfc_id' (R := ℝ) (a := sigma) (ha := hHerm)
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ sigma) :=
    fun f => Set.Finite.continuousOn (Matrix.finite_real_spectrum (A := sigma)) f
  calc cfc g sigma * sigma * cfc g sigma
      = cfc g sigma * cfc (fun x : ℝ => x) sigma * cfc g sigma := by
        exact congrArg (fun X => cfc g sigma * X * cfc g sigma) hsig'.symm
    _ = cfc (fun x : ℝ => g x * x) sigma * cfc g sigma := by
        have hm := cfc_mul (f := g) (g := fun x : ℝ => x) (a := sigma)
          (hf := hcont g) (hg := hcont (fun x : ℝ => x))
        have hm' : cfc g sigma * cfc (fun x : ℝ => x) sigma =
            cfc (fun x : ℝ => g x * x) sigma := by
          simpa [Function.comp_def] using hm.symm
        exact congrArg (fun X => X * cfc g sigma) hm'
    _ = cfc (fun x : ℝ => g x * x * g x) sigma := by
        have hm := cfc_mul (f := fun x : ℝ => g x * x) (g := g) (a := sigma)
          (hf := hcont (fun x : ℝ => g x * x)) (hg := hcont g)
        simpa [Function.comp_def] using hm.symm
    _ = 1 := by
        rw [← cfc_const_one (R := ℝ) (A := Matrix B B ℂ) sigma]
        apply cfc_congr
        intro x hx
        have hxpos := spectrum_pos sigma hsigma hinv x hx
        simp only [hgdef]
        calc x ^ (-1/2 : ℝ) * x * x ^ (-1/2 : ℝ)
            = (x ^ (-1/2 : ℝ) * x ^ (-1/2 : ℝ)) * x := by ring
          _ = x ^ ((-1/2 : ℝ) + (-1/2 : ℝ)) * x := by rw [Real.rpow_add hxpos]
          _ = x ^ (-1 : ℝ) * x := by norm_num
          _ = x⁻¹ * x := by rw [Real.rpow_neg_one]
          _ = 1 := inv_mul_cancel₀ hxpos.ne'


lemma largestEigenvalue_eq_sSup_eigen {I : Type} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℂ) (hW : W.IsHermitian) :
    largestEigenvalue W = sSup (Set.range hW.eigenvalues) := by
  unfold largestEigenvalue ascEigenvalues
  rw [dif_pos hW]
  congr 1
  ext r
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) (Fin.rev k), ?_⟩
    simp [Matrix.IsHermitian.eigenvalues]
  · rintro ⟨i, rfl⟩
    let k : Fin (Fintype.card I) := Fin.rev ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm i)
    refine ⟨k, ?_⟩
    simp [Matrix.IsHermitian.eigenvalues, k]

lemma psd_sub_iff_le_eigen {I : Type} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℂ) (hW : W.IsHermitian) (r : ℝ) :
    (((r : ℂ) • (1 : Matrix I I ℂ) - W).PosSemidef) ↔
      ∀ i, r ≥ hW.eigenvalues i := by
  set U := hW.eigenvectorUnitary
  have hdiag : Matrix.diagonal (fun i => (r : ℂ) - (hW.eigenvalues i : ℂ))
      = (r : ℂ) • (1 : Matrix I I ℂ) -
          Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  have hWspec : W = (U : Matrix I I ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) *
      star (U : Matrix I I ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hW.spectral_theorem
  have hU1 : (U : Matrix I I ℂ) * star (U : Matrix I I ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  have hX : (r : ℂ) • (1 : Matrix I I ℂ) - W =
      (U : Matrix I I ℂ) * Matrix.diagonal (fun i => (r : ℂ) - (hW.eigenvalues i : ℂ)) *
        star (U : Matrix I I ℂ) := by
    rw [hdiag]
    calc (r : ℂ) • (1 : Matrix I I ℂ) - W
        = (r : ℂ) • (1 : Matrix I I ℂ) -
            (U : Matrix I I ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues) *
              star (U : Matrix I I ℂ) := by
          conv_lhs => rw [hWspec]
      _ = (U : Matrix I I ℂ) * ((r : ℂ) • (1 : Matrix I I ℂ) -
            Matrix.diagonal (RCLike.ofReal ∘ hW.eigenvalues)) *
              star (U : Matrix I I ℂ) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          simp [hU1]
  rw [hX]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff
    (Unitary.isUnit_coe (U := U))]
  rw [Matrix.posSemidef_diagonal_iff]
  constructor
  · intro h i
    have hi := h i
    rw [← Complex.ofReal_sub] at hi
    exact sub_nonneg.mp (Complex.zero_le_real.mp hi)
  · intro h i
    have hle : hW.eigenvalues i ≤ r := h i
    have hsub : (0 : ℝ) ≤ r - hW.eigenvalues i := sub_nonneg.mpr hle
    have : (0 : ℂ) ≤ ((r - hW.eigenvalues i : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr hsub
    simpa [Complex.ofReal_sub] using this


variable {A : Type} [Fintype A] [DecidableEq A]
variable (rho : Matrix (A × B) (A × B) ℂ)

lemma t_comm_sigma (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    Commute (supportPower sigma (-1/2)) sigma := by
  have hHerm : sigma.IsHermitian := hsigma.1.1
  have hsig' : cfc (fun x : ℝ => x) sigma = sigma := cfc_id' (R := ℝ) (a := sigma) (ha := hHerm)
  have hc := cfc_commute_cfc (R := ℝ) (A := Matrix B B ℂ)
    (f := fun x : ℝ => x ^ (-1 / 2 : ℝ)) (g := fun x : ℝ => x) sigma
  rw [sp_eq sigma hsigma hinv]
  simpa [hsig'] using hc

lemma sigma_t_mul (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    sigma * supportPower sigma (-1/2) * supportPower sigma (-1/2) = 1 := by
  have hcomm := t_comm_sigma sigma hsigma hinv
  calc sigma * supportPower sigma (-1/2) * supportPower sigma (-1/2)
      = (supportPower sigma (-1/2) * sigma) * supportPower sigma (-1/2) := by
        rw [hcomm.eq]
    _ = 1 := t_sigma_mul sigma hsigma hinv

lemma k_star (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    star (Matrix.kronecker (1 : Matrix A A ℂ) (supportPower sigma (-1/2))) =
      Matrix.kronecker (1 : Matrix A A ℂ) (supportPower sigma (-1/2)) := by
  rw [Matrix.star_eq_conjTranspose]
  have ht : (supportPower sigma (-1/2))ᴴ = supportPower sigma (-1/2) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact t_herm sigma hsigma hinv
  change ((1 : Matrix A A ℂ) ⊗ₖ (supportPower sigma (-1/2)))ᴴ =
      (1 : Matrix A A ℂ) ⊗ₖ (supportPower sigma (-1/2))
  rw [Matrix.conjTranspose_kronecker]
  simp [ht]

lemma k_X_k (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    Matrix.kronecker (1 : Matrix A A ℂ) (supportPower sigma (-1/2)) *
      Matrix.kronecker (1 : Matrix A A ℂ) sigma *
      Matrix.kronecker (1 : Matrix A A ℂ) (supportPower sigma (-1/2)) = 1 := by
  let t := supportPower sigma (-1/2)
  have hts : t * sigma * t = 1 := t_sigma_mul sigma hsigma hinv
  change ((1 : Matrix A A ℂ) ⊗ₖ t) * ((1 : Matrix A A ℂ) ⊗ₖ sigma) *
      ((1 : Matrix A A ℂ) ⊗ₖ t) = 1
  rw [← Matrix.mul_kronecker_mul]
  rw [← Matrix.mul_kronecker_mul]
  rw [show t * sigma * t = 1 from hts]
  simpa [Matrix.kronecker] using
    (Matrix.one_kronecker_one (m := A) (n := B) (α := ℂ))

lemma k_unit (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    IsUnit (Matrix.kronecker (1 : Matrix A A ℂ) (supportPower sigma (-1/2))) := by
  let t := supportPower sigma (-1/2)
  have hts : t * sigma * t = 1 := t_sigma_mul sigma hsigma hinv
  have hstt : sigma * t * t = 1 := sigma_t_mul sigma hsigma hinv
  have htunit : IsUnit t := by
    refine ⟨⟨t, sigma * t, ?_, ?_⟩, rfl⟩
    · simpa [Matrix.mul_assoc] using hts
    · simpa [Matrix.mul_assoc] using hstt
  change IsUnit ((1 : Matrix A A ℂ) ⊗ₖ t)
  exact Matrix.IsUnit.kronecker (isUnit_one) htunit

lemma w_psd (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma)
    (hrho : IsDensityMatrix rho) :
    (weightedOperator rho sigma (-1/2)).PosSemidef := by
  let K := Matrix.kronecker (1 : Matrix A A ℂ) (supportPower sigma (-1/2))
  have hKstar : star K = K := k_star sigma hsigma hinv
  have hKu : IsUnit K := k_unit sigma hsigma hinv
  have h : (star K * rho * K).PosSemidef ↔ rho.PosSemidef :=
    Matrix.IsUnit.posSemidef_star_left_conjugate_iff (U := K) hKu
  have hW : weightedOperator rho sigma (-1/2) = star K * rho * K := by
    rw [hKstar]; rfl
  rw [hW]
  exact h.mpr hrho.1

lemma threshold_iff (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma)
    (hrho : IsDensityMatrix rho) (l : ℝ) :
    (((((2 : ℝ) ^ l : ℝ) : ℂ) •
        Matrix.kronecker (1 : Matrix A A ℂ) sigma - rho).PosSemidef) ↔
      ((((2 : ℝ) ^ l : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) -
        weightedOperator rho sigma (-1/2)).PosSemidef := by
  let K := Matrix.kronecker (1 : Matrix A A ℂ) (supportPower sigma (-1/2))
  let X := Matrix.kronecker (1 : Matrix A A ℂ) sigma
  let c : ℂ := ((2 : ℝ) ^ l : ℝ)
  have hKstar : star K = K := k_star sigma hsigma hinv
  have hKu : IsUnit K := k_unit sigma hsigma hinv
  have hKXK : K * X * K = 1 := k_X_k sigma hsigma hinv
  have hXeq : K * (c • X - rho) * K =
      c • (1 : Matrix (A × B) (A × B) ℂ) - weightedOperator rho sigma (-1/2) := by
    calc K * (c • X - rho) * K
        = (K * (c • X) - K * rho) * K := by rw [Matrix.mul_sub]
      _ = K * (c • X) * K - K * rho * K := by rw [Matrix.sub_mul]
      _ = c • (K * X * K) - K * rho * K := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = c • (1 : Matrix (A × B) (A × B) ℂ) - weightedOperator rho sigma (-1/2) := by
          rw [hKXK]
          rfl
  have hcongr : ((star K * (c • X - rho) * K).PosSemidef) ↔
      ((c • X - rho).PosSemidef) :=
    Matrix.IsUnit.posSemidef_star_left_conjugate_iff (U := K) hKu
  rw [hKstar] at hcongr
  rw [← hXeq]
  exact hcongr.symm


lemma largestEigenvalue_le_iff {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (W : Matrix I I ℂ) (hW : W.IsHermitian) (r : ℝ) :
    largestEigenvalue W ≤ r ↔ ∀ i, hW.eigenvalues i ≤ r := by
  rw [largestEigenvalue_eq_sSup_eigen W hW]
  rw [csSup_le_iff (Set.finite_range hW.eigenvalues).bddAbove (Set.range_nonempty _)]
  constructor
  · intro h i
    exact h (hW.eigenvalues i) ⟨i, rfl⟩
  · intro h x hx
    obtain ⟨i, rfl⟩ := hx
    exact h i

lemma largestEigenvalue_pos {I : Type} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℂ) (hWpsd : W.PosSemidef) (hWne : W ≠ 0) :
    0 < largestEigenvalue W := by
  have hW : W.IsHermitian := hWpsd.1
  rw [largestEigenvalue_eq_sSup_eigen W hW]
  have hne : hW.eigenvalues ≠ 0 := by
    intro heq
    exact hWne ((hW.eigenvalues_eq_zero_iff).mp heq)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hpos : 0 < hW.eigenvalues i :=
    lt_of_le_of_ne (hWpsd.eigenvalues_nonneg i) (Ne.symm hi)
  have hbdd : BddAbove (Set.range hW.eigenvalues) :=
    (Set.finite_range hW.eigenvalues).bddAbove
  exact lt_of_lt_of_le hpos (le_csSup hbdd ⟨i, rfl⟩)

lemma w_ne_zero (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma)
    (hrho : IsDensityMatrix rho) :
    weightedOperator rho sigma (-1/2) ≠ 0 := by
  intro h0
  let K := Matrix.kronecker (1 : Matrix A A ℂ) (supportPower sigma (-1/2))
  have hKu : IsUnit K := k_unit sigma hsigma hinv
  have hK : K * rho * K = 0 := by
    simpa [K, weightedOperator] using h0
  have hRe : rho ≠ 0 := by
    intro hr0
    have htr := hrho.2
    rw [hr0] at htr
    simp at htr
  have h1 : K * (rho * K) = 0 := by simpa [Matrix.mul_assoc] using hK
  have h2 : rho * K = 0 := (IsUnit.mul_right_eq_zero hKu).mp h1
  have h3 : rho = 0 := (IsUnit.mul_left_eq_zero hKu).mp h2
  exact hRe h3

lemma maxRelative_eq_elog [Nonempty A] [Nonempty B] (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma)
    (hrho : IsDensityMatrix rho) :
    maxRelative rho (Matrix.kronecker (1 : Matrix A A ℂ) sigma) =
      elog (largestEigenvalue (weightedOperator rho sigma (-1/2))) := by
  set W := weightedOperator rho sigma (-1/2)
  set lam := largestEigenvalue W
  have hWpsd : W.PosSemidef := w_psd sigma rho hsigma hinv hrho
  have hWne : W ≠ 0 := w_ne_zero sigma rho hsigma hinv hrho
  have hWherm : W.IsHermitian := hWpsd.1
  have hlam : 0 < lam := largestEigenvalue_pos W hWpsd hWne
  let L : ℝ := Real.logb 2 lam
  have hpowL : (2 : ℝ) ^ L = lam := Real.rpow_logb (by norm_num) (by norm_num) hlam
  unfold maxRelative
  set S : Set EReal := {v : EReal | ∃ l : ℝ, v = (l : EReal) ∧
    (((((2 : ℝ) ^ l : ℝ) : ℂ) •
      Matrix.kronecker (1 : Matrix A A ℂ) sigma - rho).PosSemidef)}
  have hmemL : (L : EReal) ∈ S := by
    refine ⟨L, rfl, ?_⟩
    rw [threshold_iff sigma rho hsigma hinv hrho L]
    rw [hpowL]
    exact (psd_sub_iff_le_eigen W hWherm lam).mpr
      ((largestEigenvalue_le_iff W hWherm lam).mp le_rfl)
  have hle : sInf S ≤ (L : EReal) := sInf_le hmemL
  have hge : (L : EReal) ≤ sInf S := by
    apply le_sInf
    intro v hv
    obtain ⟨l, rfl, hcond⟩ := hv
    have hcondW : (((((2 : ℝ) ^ l : ℝ) : ℂ) •
        (1 : Matrix (A × B) (A × B) ℂ) - W).PosSemidef) := by
      exact (threshold_iff sigma rho hsigma hinv hrho l).mp hcond
    have hall : ∀ i, hWherm.eigenvalues i ≤ (2 : ℝ) ^ l := by
      have hps := (psd_sub_iff_le_eigen W hWherm ((2 : ℝ) ^ l)).mp hcondW
      intro i
      exact hps i
    have hlamle : lam ≤ (2 : ℝ) ^ l :=
      (largestEigenvalue_le_iff W hWherm ((2 : ℝ) ^ l)).mpr hall
    have hLl : L ≤ l := by
      have hb : (1 : ℝ) < 2 := by norm_num
      have h := (Real.logb_le_iff_le_rpow (b := 2) (x := lam) (y := l) hb hlam).mpr hlamle
      simpa [L] using h
    exact EReal.coe_le_coe_iff.mpr hLl
  have heq : sInf S = (L : EReal) := le_antisymm hle hge
  rw [heq]
  simp [elog, L, hlam]


lemma trace_mul_diag_re {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) (d : I → ℝ) :
    ((X * Matrix.diagonal (RCLike.ofReal ∘ d)).trace).re =
      ∑ i, (X i i).re * d i := by
  have htr : (X * Matrix.diagonal (RCLike.ofReal ∘ d)).trace =
      ∑ i, X i i * (d i : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      simp at hi
  rw [htr, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.mul_re]
  simp

lemma trace_conj_pos {I : Type} [Fintype I] [DecidableEq I]
    {theta : Matrix I I ℂ} (hth : theta.PosSemidef) (U : Matrix.unitaryGroup I ℂ) :
    (star (U : Matrix I I ℂ) * theta * (U : Matrix I I ℂ)).PosSemidef := by
  exact (Matrix.IsUnit.posSemidef_star_left_conjugate_iff
    (Unitary.isUnit_coe (U := U))).mpr hth

lemma trace_pos_re {I : Type} [Fintype I] [DecidableEq I]
    {Y : Matrix I I ℂ} (hY : Y.PosSemidef) (i : I) :
    0 ≤ (Y i i).re :=
  (Complex.nonneg_iff.mp (hY.diag_nonneg (i := i))).1

lemma trace_mul_le_largest {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (W : Matrix I I ℂ) (hW : W.IsHermitian) (theta : Matrix I I ℂ)
    (hth : IsDensityMatrix theta) :
    (theta * W).trace.re ≤ largestEigenvalue W := by
  set U := hW.eigenvectorUnitary
  let d : I → ℝ := hW.eigenvalues
  let D : Matrix I I ℂ := Matrix.diagonal (RCLike.ofReal ∘ d)
  have hWspec : W = (U : Matrix I I ℂ) * D * star (U : Matrix I I ℂ) := by
    simpa [D, d, Unitary.conjStarAlgAut_apply] using hW.spectral_theorem
  let Y : Matrix I I ℂ := star (U : Matrix I I ℂ) * theta * (U : Matrix I I ℂ)
  have hYpsd : Y.PosSemidef := trace_conj_pos hth.1 U
  have htr1 : (theta * W).trace.re = (Y * D).trace.re := by
    have hcyc : (theta * W).trace = (Y * D).trace := by
      rw [hWspec]
      rw [show theta * ((U : Matrix I I ℂ) * D * star (U : Matrix I I ℂ)) =
          (theta * (U : Matrix I I ℂ) * D) * star (U : Matrix I I ℂ) by
        simp [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
      rw [show star (U : Matrix I I ℂ) * (theta * (U : Matrix I I ℂ) * D) =
          Y * D by simp [Y, Matrix.mul_assoc]]
    rw [hcyc]
  have hdiag := trace_mul_diag_re Y d
  rw [htr1, hdiag]
  have hYtrace : ∑ i, (Y i i).re = 1 := by
    have hYt : (Y.trace).re = 1 := by
      have hcyc2 : Y.trace = theta.trace := by
        have hU1 : (U : Matrix I I ℂ) * star (U : Matrix I I ℂ) = 1 :=
          Unitary.coe_mul_star_self U
        dsimp [Y]
        rw [Matrix.trace_mul_comm]
        rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
      rw [hcyc2, hth.2]
      simp
    have hsumre : (Y.trace).re = ∑ i, (Y i i).re := by
      rw [Matrix.trace, Complex.re_sum]
      simp
    rw [← hsumre, hYt]
  have hdub : ∀ i, d i ≤ largestEigenvalue W := by
    intro i
    exact (largestEigenvalue_le_iff W hW (largestEigenvalue W)).mp le_rfl i
  calc ∑ i, (Y i i).re * d i
      ≤ ∑ i, (Y i i).re * largestEigenvalue W := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (hdub i) (trace_pos_re hYpsd i)
    _ = (∑ i, (Y i i).re) * largestEigenvalue W := by
        rw [Finset.sum_mul]
    _ = largestEigenvalue W := by
        rw [hYtrace, one_mul]


lemma exists_density_trace_eq_largest {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (W : Matrix I I ℂ) (hW : W.IsHermitian) :
    ∃ theta : Matrix I I ℂ, IsDensityMatrix theta ∧
      (theta * W).trace.re = largestEigenvalue W := by
  set lam := largestEigenvalue W
  have hmem : lam ∈ Set.range hW.eigenvalues := by
    rw [show lam = sSup (Set.range hW.eigenvalues) from
      largestEigenvalue_eq_sSup_eigen W hW]
    exact Set.Nonempty.csSup_mem (Set.range_nonempty _) (Set.finite_range _)
  obtain ⟨i, hi⟩ := hmem
  let v : EuclideanSpace ℂ I := hW.eigenvectorBasis i
  let a : I → ℂ := ⇑v
  let theta : Matrix I I ℂ := Matrix.vecMulVec a (star a)
  have htheta_psd : theta.PosSemidef := Matrix.posSemidef_vecMulVec_self_star a
  have htheta_trace : theta.trace = 1 := by
    rw [Matrix.trace_vecMulVec]
    rw [dotProduct]
    have htermmul : ∀ j, a j * star (a j) = ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      simpa [Pi.star_def] using (Complex.mul_conj' (a j) : a j * conj (a j) = (‖a j‖ ^ 2 : ℂ))
    simp_rw [Pi.star_def, htermmul]
    rw [← Complex.ofReal_sum]
    congr 1
    have hnorm := EuclideanSpace.norm_sq_eq v
    have hvnorm : ‖v‖ = 1 := by simp [v]
    have hsum : ∑ j, ‖a j‖ ^ 2 = 1 := by
      simpa [a, hvnorm] using hnorm.symm
    exact hsum
  have hmul : W *ᵥ a = (lam : ℂ) • a := by
    have hbase := hW.mulVec_eigenvectorBasis i
    have hrealsmul : W *ᵥ a = (hW.eigenvalues i) • a := by
      simpa [a, v] using hbase
    rw [hrealsmul, hi]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) lam a]
    rfl
  have htrace_prod : (theta * W).trace = (lam : ℂ) := by
    rw [Matrix.trace_mul_comm]
    rw [show theta = Matrix.vecMulVec a (star a) from rfl]
    rw [Matrix.mul_vecMulVec]
    rw [Matrix.trace_vecMulVec]
    rw [hmul]
    have hdot : a ⬝ᵥ star a = 1 := by
      rw [← Matrix.trace_vecMulVec]
      exact htheta_trace
    rw [smul_dotProduct, hdot]
    simp
  refine ⟨theta, ⟨htheta_psd, htheta_trace⟩, ?_⟩
  rw [htrace_prod]
  simp



end MinEntropyAux

open MinEntropyAux

/-- Lemma 3.5, PDF p.10, (3.7): both the spectral formula and its variational maximum.
The reference is an invertible NORMALIZED density, and theta ranges over densities. -/
theorem solution {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (rho : Matrix (A × B) (A × B) ℂ) (sigma : Matrix B B ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma) (hinv : IsUnit sigma) :
    conditionalMin rho sigma = -elog (largestEigenvalue (weightedOperator rho sigma (-1 / 2))) ∧
    IsGreatest {r : ℝ | ∃ theta : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix theta ∧ r = tr (theta * weightedOperator rho sigma (-1 / 2))}
      (largestEigenvalue (weightedOperator rho sigma (-1 / 2))) := by
  set W := weightedOperator rho sigma (-1 / 2)
  have hWpsd : W.PosSemidef := w_psd sigma rho hsigma hinv hrho
  have hWherm : W.IsHermitian := hWpsd.1
  constructor
  · unfold conditionalMin
    rw [maxRelative_eq_elog sigma rho hsigma hinv hrho]
  · refine ⟨?_, ?_⟩
    · obtain ⟨theta, htheta, htr⟩ := exists_density_trace_eq_largest W hWherm
      refine ⟨theta, htheta, ?_⟩
      simpa [tr] using htr.symm
    · intro r hr
      obtain ⟨theta, htheta, rfl⟩ := hr
      have h := trace_mul_le_largest W hWherm theta htheta
      simpa [tr] using h


end
