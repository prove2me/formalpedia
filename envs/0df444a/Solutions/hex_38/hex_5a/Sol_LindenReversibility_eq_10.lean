-- Prove2me | solution 1 for LindenReversibility.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:06:11.690097+00:00
-- url     : https://prove2.me/submissions/2b99feb1-15a9-4ff7-837a-8a7d1c3f9136

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_bd.hex_00.Def_LindenReversibility_relEntropy
import Definitions.hex_da.hex_b1.Def_QAlgorithms_Papers_Independent_Information100_P56

open QAlgorithms (IsDensityMatrix)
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

namespace LREnt

lemma cfc_eq_spec {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (g : ℝ → ℝ) :
    cfc g A = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (g (hA.eigenvalues i) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← Matrix.star_eq_conjTranspose]
  rfl

lemma xlogx_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) :
    cfc (fun x : ℝ => x * Real.log x) ρ = ρ * cfc Real.log ρ := by
  have hfin := Matrix.finite_real_spectrum (A := ρ)
  rw [cfc_mul (fun x : ℝ => x) Real.log ρ (hfin.continuousOn _) (hfin.continuousOn _)]
  by_cases h : IsSelfAdjoint ρ
  · rw [cfc_id' ℝ ρ]
  · rw [cfc_apply_of_not_predicate ρ h, cfc_apply_of_not_predicate ρ h]; simp

lemma tr_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (r t : ι → ℝ) :
    (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ *
      (V * Matrix.diagonal (fun i => (t i : ℂ)) * Vᴴ)).trace.re =
      ∑ i, r i * ∑ j, Complex.normSq ((Uᴴ * V) i j) * t j := by
  have e : U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ *
      (V * Matrix.diagonal (fun i => (t i : ℂ)) * Vᴴ) =
      U * (Matrix.diagonal (fun i => (r i : ℂ)) * (Uᴴ * (V * (Matrix.diagonal (fun i => (t i : ℂ))
        * Vᴴ)))) := by
    simp only [Matrix.mul_assoc]
  have e' : Matrix.diagonal (fun i => (r i : ℂ)) * (Uᴴ * (V * (Matrix.diagonal (fun i => (t i : ℂ))
        * Vᴴ))) * U = Matrix.diagonal (fun i => (r i : ℂ)) *
      ((Uᴴ * V) * Matrix.diagonal (fun j => (t j : ℂ)) * (Uᴴ * V)ᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, e', Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul, diag_conj_re]

lemma tr_mul_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (g : ℝ → ℝ) :
    (ρ * cfc g σ).trace.re = ∑ i, hρ.eigenvalues i *
      ∑ j, Complex.normSq (((hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) i j) * g (hσ.eigenvalues j) := by
  have e1 := spec' ρ hρ
  have e2 := cfc_eq_spec σ hσ g
  calc (ρ * cfc g σ).trace.re = ((hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * ((hσ.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => (g (hσ.eigenvalues i) : ℂ)) *
        (hσ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ)).trace.re := by
          rw [← e2]; exact congrArg (fun M => (M * cfc g σ).trace.re) e1
    _ = _ := tr_aux _ _ (uL hρ.eigenvectorUnitary.2) _ _

lemma col_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ) (hV : Vᴴ * V = 1)
    (s : ι → ℝ) (j : ι) (hs : s j = 0) :
    (V * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ) *ᵥ (V *ᵥ Pi.single j 1) = 0 := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single]
  simp [hs]

lemma klein {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    0 ≤ (cfc (fun x : ℝ => x * Real.log x) ρ - ρ * cfc Real.log σ).trace.re := by
  have hρH := hρ.1
  have hσH := hσ.1
  set U : Matrix ι ι ℂ := (hρH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set V : Matrix ι ι ℂ := (hσH.eigenvectorUnitary : Matrix ι ι ℂ) with hV
  have hUu : U ∈ Matrix.unitaryGroup ι ℂ := hρH.eigenvectorUnitary.2
  have hVu : V ∈ Matrix.unitaryGroup ι ℂ := hσH.eigenvectorUnitary.2
  set r := hρH.eigenvalues
  set s := hσH.eigenvalues
  set G := Uᴴ * V with hG
  have hGu : G ∈ Matrix.unitaryGroup ι ℂ := by
    have : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose] using uL hUu
    exact Submonoid.mul_mem _ this hVu
  set Bm : Matrix ι ι ℝ := Matrix.of fun i j => Complex.normSq (G i j) with hBm
  have hB := ds_of_unitary G hGu
  have hr0 : ∀ i, 0 ≤ r i := hρ.eigenvalues_nonneg
  have hs0 : ∀ j, 0 ≤ s j := hσ.eigenvalues_nonneg
  have h1 : (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re = ∑ i, r i * Real.log (r i) :=
    trace_cfc_herm ρ hρH _
  have h2 : (ρ * cfc Real.log σ).trace.re = ∑ i, r i * ∑ j, Bm i j * Real.log (s j) :=
    tr_mul_cfc ρ σ hρH hσH Real.log
  have hsum : ∑ i, r i = ∑ j, s j := by
    have := congrArg Complex.re htr
    rw [hρH.trace_eq_sum_eigenvalues, hσH.trace_eq_sum_eigenvalues] at this
    simpa using this
  -- support
  have hsupp : ∀ i j, s j = 0 → r i * Bm i j = 0 := by
    intro i j hsj
    set e : ι → ℂ := Pi.single j 1
    have hσv : σ *ᵥ (V *ᵥ e) = 0 := by
      have hσeq : σ = V * Matrix.diagonal (fun i => (s i : ℂ)) * Vᴴ := spec' σ hσH
      rw [congrArg (· *ᵥ (V *ᵥ e)) hσeq]
      exact col_aux V (uL hVu) s j hsj
    have hρv : ρ *ᵥ (V *ᵥ e) = 0 := by
      have := hker (show V *ᵥ e ∈ LinearMap.ker σ.mulVecLin by simpa using hσv)
      simpa using this
    have hjj : (Vᴴ * ρ * V) j j = 0 := by
      have : (Vᴴ * ρ * V) *ᵥ e = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hρv, Matrix.mulVec_zero]
      have h' := congrFun this j
      rw [Matrix.mulVec_single_one] at h'
      simpa using h'
    have hconj : Vᴴ * ρ * V = Gᴴ * Matrix.diagonal (fun i => (r i : ℂ)) * Gᴴᴴ := by
      have hρeq : ρ = U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ := spec' ρ hρH
      rw [congrArg (fun M => Vᴴ * M * V) hρeq]
      simp only [hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hre := diag_conj_re Gᴴ r j
    rw [← hconj, hjj, Complex.zero_re] at hre
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      mul_nonneg (Complex.normSq_nonneg _) (hr0 i))).1 hre.symm i (Finset.mem_univ _)
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj] at hterm
    simp only [hBm, Matrix.of_apply]; linarith
  have hpt : ∀ i j, Bm i j * (r i - s j) ≤
      Bm i j * (r i * Real.log (r i) - r i * Real.log (s j)) := by
    intro i j
    have hb : 0 ≤ Bm i j := nonneg_of_mem_doublyStochastic hB
    rcases (hr0 i).eq_or_lt with hri | hri
    · rw [← hri]; simp only [zero_mul, sub_zero, zero_sub, mul_neg, mul_zero]
      exact neg_nonpos.mpr (mul_nonneg hb (hs0 j))
    rcases (hs0 j).eq_or_lt with hsj | hsj
    · have := hsupp i j hsj.symm
      have : Bm i j = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact h
      rw [this]; simp
    · apply mul_le_mul_of_nonneg_left _ hb
      have hl := Real.log_le_sub_one_of_pos (div_pos hsj hri)
      rw [Real.log_div hsj.ne' hri.ne'] at hl
      have : r i * (Real.log (s j) - Real.log (r i)) ≤ r i * (s j / r i - 1) :=
        mul_le_mul_of_nonneg_left hl hri.le
      have e3 : r i * (s j / r i - 1) = s j - r i := by field_simp
      rw [e3] at this
      linarith
  rw [Matrix.trace_sub, Complex.sub_re, h1, h2]
  have hrow : ∀ i, ∑ j, Bm i j = 1 := sum_row_of_mem_doublyStochastic hB
  have hcol : ∀ j, ∑ i, Bm i j = 1 := sum_col_of_mem_doublyStochastic hB
  have eA : ∑ i, r i * Real.log (r i) - ∑ i, r i * ∑ j, Bm i j * Real.log (s j) =
      ∑ i, ∑ j, Bm i j * (r i * Real.log (r i) - r i * Real.log (s j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.sum_mul, hrow, one_mul]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  have eB : ∑ i, ∑ j, Bm i j * (r i - s j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => Bm i j * s j)]
    have : ∑ i, ∑ j, Bm i j * r i = ∑ i, r i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hrow, one_mul]
    have h2' : ∑ j, ∑ i, Bm i j * s j = ∑ j, s j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hcol, one_mul]
    rw [this, h2', hsum, sub_self]
  rw [eA, ← eB]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j

end LREnt

namespace LREnt

lemma ker_mix {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (ρk : Fin n → Matrix I I ℂ) (hρk : ∀ k, (ρk k).PosSemidef)
    (k : Fin n) (hk : p k ≠ 0) :
    LinearMap.ker (∑ k, (p k : ℂ) • ρk k).mulVecLin ≤ LinearMap.ker (ρk k).mulVecLin := by
  intro v hv
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have h0 : star v ⬝ᵥ ((∑ k, (p k : ℂ) • ρk k) *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [Matrix.sum_mulVec, dotProduct_sum] at h0
  have h0re := congrArg Complex.re h0
  rw [Complex.re_sum, Complex.zero_re] at h0re
  have hterm : ∀ j, (star v ⬝ᵥ (((p j : ℂ) • ρk j) *ᵥ v)).re =
      p j * (star v ⬝ᵥ (ρk j *ᵥ v)).re := by
    intro j
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [hterm] at h0re
  have hnn : ∀ j, 0 ≤ p j * (star v ⬝ᵥ (ρk j *ᵥ v)).re := fun j =>
    mul_nonneg (hp0 j) ((hρk j).re_dotProduct_nonneg v)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).1 h0re k (Finset.mem_univ _)
  have hre : (star v ⬝ᵥ (ρk k *ᵥ v)).re = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hk
    · exact h
  have hnonneg := (hρk k).dotProduct_mulVec_nonneg v
  have him : (star v ⬝ᵥ (ρk k *ᵥ v)).im = 0 := ((Complex.nonneg_iff.mp hnonneg).2).symm
  have hz : star v ⬝ᵥ (ρk k *ᵥ v) = 0 := Complex.ext hre him
  exact ((hρk k).dotProduct_mulVec_zero_iff v).mp hz

end LREnt

open LREnt in
theorem solution {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (ρk : Fin n → Matrix I I ℂ)
    (hρk : ∀ k, IsDensityMatrix (ρk k)) (ρ : Matrix I I ℂ) (hρ : ρ = ∑ k, (p k : ℂ) • ρk k)
    (σ : Matrix I I ℂ) (hσ : IsDensityMatrix σ) :
    ∑ k, ENNReal.ofReal (p k) * LindenReversibility.relEntropy (ρk k) σ =
      ∑ k, ENNReal.ofReal (p k) * LindenReversibility.relEntropy (ρk k) ρ +
        LindenReversibility.relEntropy ρ σ := by
  have hpsd : ∀ k, (ρk k).PosSemidef := fun k => (hρk k).1
  have hρpsd : ρ.PosSemidef := by
    rw [hρ]; exact Matrix.posSemidef_sum _ fun k _ => (hpsd k).smul (by exact_mod_cast hp0 k)
  have hρtr : ρ.trace = 1 := by
    rw [hρ, Matrix.trace_sum]
    simp only [Matrix.trace_smul, (hρk _).2, smul_eq_mul, mul_one]
    exact_mod_cast hp1
  have hkerk : ∀ k, p k ≠ 0 → LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker (ρk k).mulVecLin := by
    intro k hk; rw [hρ]; exact ker_mix p hp0 ρk hpsd k hk
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · set T : Matrix I I ℂ → Matrix I I ℂ → ℝ := fun X Y =>
      (cfc (fun x : ℝ => x * Real.log x) X - X * cfc Real.log Y).trace.re with hT
    have t1 : ∀ k, ENNReal.ofReal (p k) * LindenReversibility.relEntropy (ρk k) σ =
        ENNReal.ofReal (p k * T (ρk k) σ) := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · rw [LindenReversibility.relEntropy, if_pos (hker.trans (hkerk k hk)),
          ← ENNReal.ofReal_mul (hp0 k)]
    have t2 : ∀ k, ENNReal.ofReal (p k) * LindenReversibility.relEntropy (ρk k) ρ =
        ENNReal.ofReal (p k * T (ρk k) ρ) := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · rw [LindenReversibility.relEntropy, if_pos (hkerk k hk), ← ENNReal.ofReal_mul (hp0 k)]
    have t3 : LindenReversibility.relEntropy ρ σ = ENNReal.ofReal (T ρ σ) := by
      rw [LindenReversibility.relEntropy, if_pos hker]
    have n1 : ∀ k, 0 ≤ p k * T (ρk k) σ := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · exact mul_nonneg (hp0 k) (klein _ _ (hpsd k) hσ.1 (by rw [(hρk k).2, hσ.2])
          (hker.trans (hkerk k hk)))
    have n2 : ∀ k, 0 ≤ p k * T (ρk k) ρ := by
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      · exact mul_nonneg (hp0 k) (klein _ _ (hpsd k) hρpsd (by rw [(hρk k).2, hρtr])
          (hkerk k hk))
    have n3 : 0 ≤ T ρ σ := klein _ _ hρpsd hσ.1 (by rw [hρtr, hσ.2]) hker
    simp only [t1, t2, t3]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => n1 k,
      ← ENNReal.ofReal_sum_of_nonneg fun k _ => n2 k,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => n2 k) n3]
    congr 1
    have lin : ∀ M : Matrix I I ℂ, ∑ k, p k * (ρk k * M).trace.re = (ρ * M).trace.re := by
      intro M
      rw [hρ, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hl1 := lin (cfc Real.log σ)
    have hl2 := lin (cfc Real.log ρ)
    have hx : (cfc (fun x : ℝ => x * Real.log x) ρ).trace.re = (ρ * cfc Real.log ρ).trace.re := by
      rw [xlogx_eq]
    simp only [hT, Matrix.trace_sub, Complex.sub_re, mul_sub, Finset.sum_sub_distrib]
    linarith
  · obtain ⟨v, hv1, hv2⟩ := SetLike.not_le_iff_exists.mp hker
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv1 hv2
    have hsum : ∑ k, (p k : ℂ) • (ρk k *ᵥ v) ≠ 0 := by
      rw [hρ, Matrix.sum_mulVec] at hv2
      simpa [Matrix.smul_mulVec] using hv2
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hpk : p k ≠ 0 := by intro h; apply hk; simp [h]
    have hρkv : ρk k *ᵥ v ≠ 0 := by intro h; apply hk; simp [h]
    have htop : LindenReversibility.relEntropy (ρk k) σ = ⊤ := by
      rw [LindenReversibility.relEntropy, if_neg]
      intro hle
      have := hle (show v ∈ LinearMap.ker σ.mulVecLin by simpa using hv1)
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      exact hρkv this
    have htop2 : LindenReversibility.relEntropy ρ σ = ⊤ := by
      rw [LindenReversibility.relEntropy, if_neg hker]
    rw [htop2, add_top, ENNReal.sum_eq_top]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [htop, ENNReal.mul_top]
    simpa using lt_of_le_of_ne (hp0 k) (Ne.symm hpk)
