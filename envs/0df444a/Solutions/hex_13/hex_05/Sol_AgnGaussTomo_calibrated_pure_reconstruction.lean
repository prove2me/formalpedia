-- Prove2me | solution 1 for AgnGaussTomo.calibrated_pure_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:32:55.316835+00:00
-- url     : https://prove2.me/submissions/de5b217d-d20d-4829-a60a-c2ad8ff5dd28

import Mathlib
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_47.hex_d9.Thm_BosonicLearn_loewner_inv_form_le
import Theorems.hex_1d.hex_b3.Thm_BosonicResources_lemma_A3

import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss

/-! Calibrated pure Gaussian recovery from an approximate readout distribution.
The overlap and Gaussian geometry estimates follow the public BosonicResources pure Gaussian comparison proof. -/
namespace AgnGaussTomo.CalibratedPure
noncomputable section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open MarkovChainCLT (tvDist)
open scoped ENNReal Matrix

open Matrix Finset
open scoped Matrix MatrixOrder BigOperators

/-- Simultaneous diagonalization of two positive definite real quadratic forms by congruence. -/
private lemma sim_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (T : Matrix ι ι ℝ) (eig : ι → ℝ), IsUnit T ∧ (∀ i, 0 < eig i) ∧
      A = T * diagonal eig * Tᴴ ∧ B = T * Tᴴ := by
  let W := CFC.sqrt B
  have hW : W.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt B hB.isStrictlyPositive)
  have hW2 : W * W = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let H := W⁻¹ * A * W⁻¹
  have hH : H.PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B := W⁻¹)
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit))
    simpa only [hW.inv.isHermitian.eq] using h
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hs : H = U * diagonal hH.isHermitian.eigenvalues * Uᴴ := by
    have spec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using spec
  refine ⟨W * U, hH.isHermitian.eigenvalues, hW.isUnit.mul hU, hH.eigenvalues_pos, ?_, ?_⟩
  · calc A = W * H * W := by
           dsimp [H]
           rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hWd, Matrix.one_mul,
             Matrix.nonsing_inv_mul_cancel_right _ _ hWd]
         _ = _ := by
           conv_lhs => rw [hs]
           rw [Matrix.conjTranspose_mul, hW.isHermitian.eq]
           simp only [Matrix.mul_assoc]
  · rw [← hW2, Matrix.conjTranspose_mul, hW.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul]

private lemma relative_spectrum {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B T : Matrix ι ι ℝ) (eig : ι → ℝ) (hT : IsUnit T)
    (hA : A = T * diagonal eig * Tᴴ) (hB : B = T * Tᴴ) :
    (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace = ∑ i, (eig i - 1)^2 ∧
      (A+B).det = B.det * ∏ i, (eig i + 1) ∧ A.det = B.det * ∏ i, eig i ∧
      ∀ k : ℝ, (∀ i, 0 ≤ k * (eig i + 1) - 1) → (k • (A+B) - B).PosSemidef := by
  have hTd := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hT'd := (Matrix.isUnit_iff_isUnit_det Tᴴ).mp (by simpa using hT)
  have hplus : A+B = T * diagonal (fun i => eig i + 1) * Tᴴ := by
    rw [hA, hB, ← Matrix.diagonal_add, Matrix.diagonal_one, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  have hminus : A-B = T * diagonal (fun i => eig i - 1) * Tᴴ := by
    rw [hA, hB, ← Matrix.diagonal_sub, Matrix.diagonal_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hrel : B⁻¹ * (A-B) = (Tᴴ)⁻¹ * diagonal (fun i => eig i - 1) * Tᴴ := by
    rw [hminus, hB, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hTd]
  constructor
  · rw [Matrix.mul_assoc (B⁻¹ * (A-B)), hrel]
    let D := diagonal (fun i => eig i - 1)
    change ((Tᴴ)⁻¹ * D * Tᴴ * ((Tᴴ)⁻¹ * D * Tᴴ)).trace = _
    have h : (Tᴴ)⁻¹ * D * Tᴴ * ((Tᴴ)⁻¹ * D * Tᴴ) = (Tᴴ)⁻¹ * (D * D) * Tᴴ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT'd]
    rw [h, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hT'd, Matrix.one_mul]
    simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, pow_two]
  constructor
  · rw [hplus, hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  constructor
  · rw [hA, hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  · intro k hk
    have H := (Matrix.posSemidef_diagonal_iff.mpr hk).mul_mul_conjTranspose_same T
    have eqd : diagonal (fun i => k * (eig i + 1) - 1) =
        k • diagonal (fun i => eig i + 1) - (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [hij]
    rw [eqd, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul] at H
    rw [hplus, hB]
    exact H


/-- The determinant of the normalized midpoint of two equally voluminous covariances
has a quadratic log bound in their relative eigenvalue displacements. -/
private lemma midpoint_log_bound {ι : Type} [Fintype ι]
    (eig : ι → ℝ) (D : ℝ) (hl : ∀ i, 2/3 ≤ eig i)
    (hprod : ∏ i, eig i = 1)
    (hmid : D = ∏ i, ((eig i + 1)/2)) :
    Real.log D ≤ (3/16) * ∑ i, (eig i - 1)^2 := by
  have hpos (i : ι) : 0 < eig i := by linarith [hl i]
  let x (i : ι) := (eig i-1)^2 / (4*eig i)
  have hx0 (i : ι) : 0 ≤ x i := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hpos i).le)
  have hx1 (i : ι) : x i ≤ (3/8)*(eig i-1)^2 := by
    dsimp [x]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (hpos i))).mpr
    nlinarith [mul_nonneg (sq_nonneg (eig i-1)) (sub_nonneg.mpr (hl i))]
  have heq (i : ι) : 1 + x i = ((eig i+1)/2)^2 / eig i := by
    dsimp [x]
    field_simp [(hpos i).ne']
    ring
  have hD2 : D^2 = ∏ i, (1+x i) := by
    simp_rw [heq]
    rw [Finset.prod_div_distrib, hprod, div_one, Finset.prod_pow, hmid]
  have hlog := congrArg Real.log hD2
  rw [Real.log_pow, Real.log_prod (fun i _ => ne_of_gt (by linarith [hx0 i]))] at hlog
  have hsum : ∑ i, Real.log (1+x i) ≤ (3/8)* ∑ i, (eig i-1)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hh := Real.log_le_sub_one_of_pos (x := 1+x i) (by linarith [hx0 i])
    linarith [hx1 i]
  norm_num at hlog
  linarith

/-- A comparison of the explicit pure-state overlap with the two whitened displacements.
The normalization 2^(-d) is the common determinant in d real phase-space dimensions. -/
private lemma matrix_overlap_loss {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (z : ι → ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A.det = B.det) (hdetB : B.det = (1/2 : ℝ)^(Fintype.card ι))
    (δ : ℝ) (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1/3)
    (hcov : Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace ≤ δ)
    (hvec : Real.sqrt (z ⬝ᵥ (B⁻¹ *ᵥ z)) ≤ δ) :
    1 - (1 / Real.sqrt (A+B).det * Real.exp (-(1/2) * (z ⬝ᵥ ((A+B)⁻¹ *ᵥ z)))) ≤ (3/4*δ)^2 := by
  obtain ⟨T,eig,hu,heig,ha,hb⟩ := sim_congr A B hA hB
  obtain ⟨htr,hdet,hprod,hPSD⟩ := relative_spectrum A B T eig hu ha hb
  rw [htr] at hcov
  have hq0 : 0 ≤ ∑ i, (eig i-1)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : ∑ i, (eig i-1)^2 ≤ δ^2 := by
    nlinarith [Real.sq_sqrt hq0, mul_self_le_mul_self (Real.sqrt_nonneg _) hcov]
  have hl (i : ι) : 2/3 ≤ eig i := by
    have hm : (eig i - 1)^2 ≤ ∑ j, (eig j - 1)^2 :=
      Finset.single_le_sum (f := fun j => (eig j-1)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hd := mul_self_le_mul_self hd0 hd1
    nlinarith [sq_nonneg (eig i - 2/3)]
  have hB0 := hB.det_pos
  have hprod1 : ∏ i, eig i = 1 := by
    rw [hAB] at hprod
    exact (mul_right_inj' hB0.ne').mp (by simpa using hprod.symm : B.det * ∏ i, eig i = B.det * 1)
  have hmid : (A+B).det = ∏ i, ((eig i + 1)/2) := by
    rw [hdet, hdetB, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  have hD := (hA.add hB).det_pos
  have hlog := midpoint_log_bound eig _ hl hprod1 hmid
  have hbound := BosonicLearn.loewner_inv_form_le B (A+B) hB (hA.add hB) (3/5) (by norm_num)
    (hPSD (3/5) fun i => by linarith [hl i]) z
  have hnorm : 0 ≤ z ⬝ᵥ (B⁻¹ *ᵥ z) := by
    simpa using hB.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hmean : z ⬝ᵥ (B⁻¹ *ᵥ z) ≤ δ^2 := by
    nlinarith [Real.sq_sqrt hnorm, mul_self_le_mul_self (Real.sqrt_nonneg _) hvec]
  have hexp : 1 / Real.sqrt (A+B).det = Real.exp (-(Real.log (A+B).det /2)) := by
    rw [← Real.log_sqrt hD.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hD)]
    exact one_div _
  rw [hexp, ← Real.exp_add]
  have hineq := Real.add_one_le_exp (-(Real.log (A+B).det / 2) + -(1/2) * (z ⬝ᵥ ((A+B)⁻¹ *ᵥ z)))
  nlinarith only [hineq, hlog, hq, hbound, hmean, sq_nonneg δ]

open Matrix MeasureTheory ProbabilityTheory MarkovChainCLT
open scoped Matrix ENNReal InnerProductSpace

private lemma quadratic_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    (z ∘ e) ⬝ᵥ ((S.submatrix e e) *ᵥ (z ∘ e)) = z ⬝ᵥ (S *ᵥ z) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm = z := by ext i; simp
  rw [he, comp_equiv_dotProduct_comp_equiv]

private lemma gaussian_coordinate_change {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    (multivariateGaussian μ S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      multivariateGaussian (WithLp.toLp 2 (μ.ofLp ∘ e.symm)) (S.submatrix e.symm e.symm) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcoord (x : EuclideanSpace ℝ ι) : (L x).ofLp = x.ofLp ∘ e.symm := rfl
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨v, rfl⟩ := L.surjective t
  have hmap : charFun ((multivariateGaussian μ S).map L) (L v) = charFun (multivariateGaussian μ S) v := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [L.inner_map_map]
  rw [hmap, charFun_multivariateGaussian hS.posSemidef,
      charFun_multivariateGaussian (hS.posSemidef.submatrix e.symm)]
  change Complex.exp (↑(inner ℝ v μ) * Complex.I - ↑(v.ofLp ⬝ᵥ S *ᵥ v.ofLp)/ 2) =
    Complex.exp (↑(inner ℝ (L v) (L μ)) * Complex.I -
       ↑((L v).ofLp ⬝ᵥ S.submatrix e.symm e.symm *ᵥ (L v).ofLp)/2)
  rw [L.inner_map_map, hcoord, quadratic_reindex]

private lemma tv_map_contraction {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  unfold tvDist
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    refine le_csSup ?_ ⟨f ⁻¹' s,hf hs,rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨A,_,rfl⟩
    change |μ.real A - ν.real A| ≤ 1
    rw [abs_le]
    have hμ : μ.real A ≤ 1 := measureReal_le_one
    have hν : ν.real A ≤ 1 := measureReal_le_one
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),measureReal_nonneg (μ := ν) (s := A)]

/-- Lemma A.3 on arbitrary finite coordinate types. Coordinates can be grouped or interleaved
without affecting the bound. -/
private lemma gaussian_geometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) (ht : tvDist (multivariateGaussian (WithLp.toLp 2 u) A)
      (multivariateGaussian (WithLp.toLp 2 v) B) ≤ t) (ht' : t ≤ 1/600) :
    Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace ≤ 200*t ∧
    Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))) ≤ 200*t := by
  let e := Fintype.equivFin ι
  let P := multivariateGaussian (WithLp.toLp 2 u) A
  let Q := multivariateGaussian (WithLp.toLp 2 v) B
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have ht2 := tv_map_contraction L L.continuous.measurable P Q
  change tvDist ((multivariateGaussian (WithLp.toLp 2 u) A).map L)
     ((multivariateGaussian (WithLp.toLp 2 v) B).map L) ≤ tvDist P Q at ht2
  rw [gaussian_coordinate_change e _ _ hA, gaussian_coordinate_change e _ _ hB] at ht2
  have h := (BosonicResources.lemma_A3 _ _ _ _ (hA.submatrix e.symm.injective)
      (hB.submatrix e.symm.injective) ((ht2.trans ht).trans ht')).1.trans (ht2.trans ht)
  have hi : ((B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm) *
      (B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm)).trace =
      (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace := by
    have hsub : A.submatrix e.symm e.symm - B.submatrix e.symm e.symm =
        (A-B).submatrix e.symm e.symm := rfl
    simp only [Matrix.inv_submatrix_equiv, hsub, Matrix.submatrix_mul_equiv,
      Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun i => (B⁻¹ * (A-B) * B⁻¹ * (A-B)) i i)
  have hz : ((v ∘ e.symm) - (u ∘ e.symm)) = (v-u) ∘ e.symm := rfl
  rw [hi, hz, Matrix.inv_submatrix_equiv, quadratic_reindex] at h
  constructor <;> linarith [le_max_left (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u)))), le_max_right (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))))]

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne NuclearExpansion traceSize State)
open BosonicLearn BosonicResources
open scoped ENNReal InnerProductSpace ComplexConjugate

private lemma pure_overlap_sum {I : Type} (u v : Hilbert I) :
    (∑' i, ∑' j, rankOne u i j * rankOne v j i).re = ‖⟪v,u⟫_ℂ‖^2 := by
  have he : ∀ i j, rankOne u i j * rankOne v j i =
      (u i * star (v i)) * (v j * star (u j)) := by
    intro i j
    simp only [rankOne]
    ring
  simp_rw [he, tsum_mul_left]
  rw [tsum_mul_right]
  have hi (x y : Hilbert I) : (∑' i, x i * star (y i)) = ⟪y,x⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    rfl
  rw [hi, hi, ← inner_conj_symm u v, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma pure_residual_norm {I : Type} (u v : Hilbert I) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - ⟪v,u⟫_ℂ • v‖ = Real.sqrt (1 - ‖⟪v,u⟫_ℂ‖^2) := by
  have hs : ‖u - ⟪v,u⟫_ℂ • v‖^2 = 1 - ‖⟪v,u⟫_ℂ‖^2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, ← inner_conj_symm u v, Complex.mul_conj]
    simp [hu, hv, norm_smul, -Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    ring
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

/-- A difference of two rank-one projectors has a nuclear expansion with two terms.
Remove the component of each unit vector along the other. -/
private lemma pure_projector_dist {I : Type} (u v : Hilbert I) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    traceDist (rankOne u) (rankOne v) ≤ ENNReal.ofReal (Real.sqrt (1 - ‖⟪v,u⟫_ℂ‖^2)) := by
  classical
  let r := u - ⟪v,u⟫_ℂ • v
  let s := v - ⟪u,v⟫_ℂ • u
  let L (k : ℕ) : Hilbert I := if k = 0 then u else if k = 1 then -s else 0
  let R (k : ℕ) : Hilbert I := if k = 0 then r else if k = 1 then v else 0
  have hL {k : ℕ} (hk : k ∉ ({0,1} : Finset ℕ)) : L k = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [L, hk.1, hk.2]
  let e : NuclearExpansion (rankOne u - rankOne v) := {
    left := L
    right := R
    summable := summable_of_ne_finset_zero (s := {0,1}) fun k hk => by simp [hL hk]
    coefficients := by
      intro i j
      rw [tsum_eq_sum (s := {0,1}) (fun k hk => by simp [hL hk])]
      simp only [Finset.sum_insert (by decide : (0:ℕ) ∉ ({1}:Finset ℕ)), Finset.sum_singleton]
      simp only [L, R, if_pos, if_false, Nat.one_ne_zero, Matrix.sub_apply, rankOne]
      change u i * star (u j) - v i * star (v j) =
        u i * star (u j - ⟪v,u⟫_ℂ * v j) + (-(v i - ⟪u,v⟫_ℂ * u i)) * star (v j)
      rw [star_sub, star_mul', show star ⟪v,u⟫_ℂ = ⟪u,v⟫_ℂ from inner_conj_symm u v]
      ring }
  have hweight := iInf_le (fun e : NuclearExpansion (rankOne u - rankOne v) =>
    ENNReal.ofReal (∑' k, ‖e.left k‖ * ‖e.right k‖)) e
  change traceSize (rankOne u - rankOne v) ≤ ENNReal.ofReal (∑' k, ‖L k‖ * ‖R k‖) at hweight
  rw [tsum_eq_sum (s := {0,1}) (fun k hk => by simp [hL hk])] at hweight
  have hs : ‖s‖ = Real.sqrt (1 - ‖⟪v,u⟫_ℂ‖ ^ 2) := by
    rw [show ‖s‖ = _ from pure_residual_norm v u hv hu, norm_inner_symm]
  have hr : ‖r‖ = _ := pure_residual_norm u v hu hv
  simp [L, R, hu, hv, hr, hs] at hweight
  unfold traceDist
  apply (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  convert hweight using 1
  rw [mul_two, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]

private theorem pure_traceDist_le_overlap {I : Type} (p q : State I) (hp : IsPure p) (hq : IsPure q) :
    traceDist p.coefficients q.coefficients ≤ ENNReal.ofReal
      (Real.sqrt (1 - (∑' u, ∑' v, p.coefficients u v * q.coefficients v u).re)) := by
  obtain ⟨u, hu, heu⟩ := hp
  obtain ⟨v, hv, hev⟩ := hq
  rw [heu, hev, pure_overlap_sum]
  exact pure_projector_dist u v hu hv

open BosonicResources

private theorem traceSize_neg_le {I : Type} (X : Matrix I I ℂ) : traceSize (-X) ≤ traceSize X := by
  apply le_iInf
  intro e
  let f : NuclearExpansion (-X) := {
    left := fun k => -e.left k
    right := e.right
    summable := by simpa using e.summable
    coefficients := by
      intro i j
      change -(X i j) = ∑' k, -(e.left k i) * star (e.right k j)
      simp only [e.coefficients i j, neg_mul, tsum_neg] }
  exact (iInf_le _ f).trans (le_of_eq (by simp [f]))

private theorem traceDist_comm' {I : Type} (X Y : Matrix I I ℂ) :
    traceDist X Y = traceDist Y X := by
  have h (A B : Matrix I I ℂ) : traceDist A B ≤ traceDist B A := by
    unfold traceDist
    have h := traceSize_neg_le (B - A)
    rw [neg_sub] at h
    gcongr
  exact le_antisymm (h X Y) (h Y X)


variable {ι : Type} [Fintype ι] [DecidableEq ι]
private lemma trace_product_nonneg {A B : Matrix ι ι ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (A * B).trace := by
  let R := CFC.sqrt A
  have ht : Rᴴ = R := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have h := (hb.conjTranspose_mul_mul_same R).trace_nonneg
  rw [ht, trace_mul_cycle, show R * R = A from CFC.sqrt_mul_sqrt_self A ha.nonneg] at h
  exact h

private lemma trace_pair_mono {A B D : Matrix ι ι ℝ} (h : A ≤ B) (hd : D.PosSemidef) :
    (A * D).trace ≤ (B * D).trace := by
  have ht := trace_product_nonneg (le_iff.mp h) hd
  rwa [sub_mul, trace_sub, sub_nonneg] at ht


private theorem tv_triangle_prob {X : Type*} [MeasurableSpace X] (P Q R : ProbabilityMeasure X) :
    tvDist (P : Measure X) R ≤ tvDist (P : Measure X) Q + tvDist (Q : Measure X) R := by
  have gap (U V : ProbabilityMeasure X) {A : Set X} (hA : MeasurableSet A) :
      |(U : Measure X).real A - (V : Measure X).real A| ≤ tvDist (U : Measure X) V := by
    unfold tvDist
    refine le_csSup ?_ ⟨A, hA, rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨B, _, rfl⟩
    change |(U : Measure X).real B - (V : Measure X).real B| ≤ 1
    have hU : (U : Measure X).real B ≤ 1 := measureReal_le_one
    have hV : (V : Measure X).real B ≤ 1 := measureReal_le_one
    rw [abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := (U : Measure X)) (s := B),
      measureReal_nonneg (μ := (V : Measure X)) (s := B)]
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro _ ⟨B,hB,rfl⟩
  change |(P : Measure X).real B - (R : Measure X).real B| ≤ _
  have h : |(P : Measure X).real B - (R : Measure X).real B| ≤
      |(P : Measure X).real B - (Q : Measure X).real B| +
      |(Q : Measure X).real B - (R : Measure X).real B| := by
    simpa only [Real.dist_eq] using dist_triangle ((P : Measure X).real B)
      ((Q : Measure X).real B) ((R : Measure X).real B)
  exact h.trans (add_le_add (gap P Q hB) (gap Q R hB))


/-- Changing covariance from `C` to `S` costs at most three in the relative
Frobenius distance when `C ≤ 3 S`. -/
private lemma relative_covariance (D S C : Matrix ι ι ℝ) (hD : D.IsHermitian)
    (hS : S.PosDef) (hC : C.PosDef) (hcal : ((3:ℝ) • S-C).PosSemidef) :
    (S⁻¹*D*S⁻¹*D).trace ≤ 9*(C⁻¹*D*C⁻¹*D).trace := by
  let R := S⁻¹
  let Q := (3:ℝ) • C⁻¹
  have hR : R.PosSemidef := hS.inv.posSemidef
  have hQ : Q.PosSemidef := hC.inv.posSemidef.smul (by norm_num)
  have hle : R ≤ Q := by
    apply le_iff.mpr
    apply PosSemidef.of_dotProduct_mulVec_nonneg (hQ.isHermitian.sub hR.isHermitian)
    intro v
    simpa [R,Q,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] using
      sub_nonneg.mpr (loewner_inv_form_le C S hC hS 3 (by norm_num) hcal v)
  have hsand (P : Matrix ι ι ℝ) (hP : P.PosSemidef) : (D*P*D).PosSemidef := by
    simpa only [hD.eq] using hP.conjTranspose_mul_mul_same D
  have step1 := trace_pair_mono hle (hsand R hR)
  have step2 := trace_pair_mono hle (hsand Q hQ)
  have cyc : (Q * (D*R*D)).trace = (R * (D*Q*D)).trace := by
    calc
      _ = ((Q*D)*(R*D)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R*D)*(Q*D)).trace := trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [cyc] at step1
  have bd := step1.trans step2
  calc
    _ ≤ (Q * (D*Q*D)).trace := by simpa only [R,Matrix.mul_assoc] using bd
    _ = _ := by simp only [Q,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,Matrix.mul_assoc]; ring

private abbrev G (n : ℕ) := Fin n ⊕ Fin n
private abbrev Mat (n : ℕ) := Matrix (G n) (G n) ℝ
private abbrev Density (n : ℕ) := State (Occupation (Fin n))
private abbrev Obs (n : ℕ) := EuclideanSpace ℝ (G n)

private theorem calibrated_pair {n : ℕ} (σ π : Density n) (u v : G n → ℝ) (A B W : Mat n)
    (hσ : IsGaussianState σ u A) (hπ : IsGaussianState π v B) (pσ : IsPure σ) (pπ : IsPure π)
    (hW : W.PosSemidef) (hcal : ((2:ℝ) • B-W).PosSemidef) (t : ℝ) (ht : 0≤t) (hs : t ≤ 1/1800)
    (htv : tvDist (multivariateGaussian (WithLp.toLp 2 u) (A+W))
      (multivariateGaussian (WithLp.toLp 2 v) (B+W)) ≤ t) :
    traceDist π.coefficients σ.coefficients ≤ ENNReal.ofReal (450*t) := by
  obtain ⟨hA,hB,_,_,overlap⟩ := gaussian_overlap σ π u v A B hσ hπ
  have hC := hB.add_posSemidef hW
  have cal : ((3:ℝ) • B-(B+W)).PosSemidef := by convert hcal using 1; module
  have geom := gaussian_geometry u v (A+W) (B+W) (hA.add_posSemidef hW) hC t htv (by linarith)
  rw [add_sub_add_right_eq_sub] at geom
  have h9 := relative_covariance (A-B) B (B+W) (hA.isHermitian.sub hB.isHermitian) hB hC cal
  have cov : Real.sqrt (B⁻¹*(A-B)*B⁻¹*(A-B)).trace ≤ 600*t := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have obs := (Real.sqrt_le_iff.mp geom.1).2
    nlinarith only [h9, obs]
  have vec : Real.sqrt ((u-v) ⬝ᵥ (B⁻¹ *ᵥ (u-v))) ≤ 600*t := by
    rw [← neg_sub v u, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have obs := (Real.sqrt_le_iff.mp geom.2).2
    have bd := loewner_inv_form_le (B+W) B hC hB 3 (by norm_num) cal (v-u)
    nlinarith only [obs, bd, sq_nonneg t]
  have dA := (pure_iff_det σ u A hσ).mp pσ
  have dB := (pure_iff_det π v B hπ).mp pπ
  have detB : B.det = (1/2:ℝ)^(Fintype.card (G n)) := by
    rw [dB, Fintype.card_sum, Fintype.card_fin, pow_add, ← mul_pow]; norm_num
  have loss := matrix_overlap_loss A B (u-v) hA hB (dA.trans dB.symm) detB (600*t)
    (by positivity) (by linarith) cov vec
  have hd := pure_traceDist_le_overlap σ π pσ pπ
  rw [overlap, Complex.ofReal_re] at hd
  rw [traceDist_comm']
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [loss]⟩

private structure Candidate (n : ℕ) where
  state : Density n
  mean : G n → ℝ
  cov : Mat n
  gaussian : IsGaussianState state mean cov
  pure : IsPure state

private instance (n : ℕ) : Nonempty (Candidate n) := by
  let V := (1/2:ℝ) • (1:Mat n)
  obtain ⟨σ,h,p⟩ := pure_covariance_realization V (PosDef.one.smul (by norm_num)) (by
    dsimp only; simp [V,smul_smul]; norm_num)
  exact ⟨⟨σ,0,V,h,p⟩⟩

private def noisy {n : ℕ} (W : Mat n) (p : Candidate n) : ProbabilityMeasure (Obs n) :=
  ⟨multivariateGaussian (WithLp.toLp 2 p.mean) (p.cov + W), inferInstance⟩

private lemma tv_symm {X : Type} [MeasurableSpace X] (P Q : Measure X) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  simp_rw [abs_sub_comm (a := (P _).toReal)]

/-- A pure Gaussian decoder for a calibrated readout law, with a dimension-independent
error bound. Its choice uses only the probe, the estimated law and the fitting tolerance. -/
private theorem decoder_theorem (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n)),
      (∀ W Q, est W Q ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (π : State (Occupation (Fin n))) (v : Fin n ⊕ Fin n → ℝ)
        (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ),
        IsGaussianState π v B → IsPure π → W.PosSemidef → ((2:ℝ) • B-W).PosSemidef →
        0 ≤ t → 2*t+η ≤ 1/1800 →
        tvDist (Q : Measure _) (multivariateGaussian (WithLp.toLp 2 v) (B+W)) ≤ t →
        traceDist π.coefficients (est W Q).coefficients ≤ ENNReal.ofReal (450*(2*t+η)) := by
  classical
  let score (W : Mat n) (Q : ProbabilityMeasure (Obs n)) (p : Candidate n) :=
    tvDist (Q : Measure (Obs n)) (noisy W p : Measure (Obs n))
  have lower (W : Mat n) (Q : ProbabilityMeasure (Obs n)) : BddBelow (Set.range (score W Q)) := by
    refine ⟨0,?_⟩; rintro _ ⟨p,rfl⟩
    apply Real.sSup_nonneg; rintro _ ⟨_,_,rfl⟩; exact abs_nonneg _
  have pick (W : Mat n) (Q : ProbabilityMeasure (Obs n)) :
      ∃ p : Candidate n, score W Q p < (⨅ q, score W Q q) + η := exists_lt_of_ciInf_lt (by linarith)
  let out (W : Mat n) (Q : ProbabilityMeasure (Obs n)) := (pick W Q).choose
  refine ⟨fun W Q => (out W Q).state,fun W Q => ⟨⟨_,_,(out W Q).gaussian⟩,(out W Q).pure⟩,?_⟩
  intro W Q π v B t gπ pπ hW cal ht small good
  let ref : Candidate n := ⟨π,v,B,gπ,pπ⟩
  have fit := (pick W Q).choose_spec
  have infle := ciInf_le (lower W Q) ref
  have refbd : score W Q ref ≤ t := good
  have selbd : score W Q (out W Q) ≤ t+η := by dsimp only [out]; linarith
  have tri := tv_triangle_prob (noisy W (out W Q)) Q (noisy W ref)
  rw [tv_symm (noisy W (out W Q) : Measure (Obs n)) (Q : Measure (Obs n))] at tri
  apply calibrated_pair _ π _ v _ B W (out W Q).gaussian gπ (out W Q).pure pπ hW cal (2*t+η)
    (by linarith) small
  change tvDist (noisy W (out W Q) : Measure (Obs n)) (noisy W ref : Measure (Obs n)) ≤ _
  change _ ≤ score W Q (out W Q) + score W Q ref at tri
  linarith

end
end AgnGaussTomo.CalibratedPure

open MeasureTheory ProbabilityTheory Matrix BosonicResources BosonicLearn MarkovChainCLT
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix MatrixOrder

theorem solution (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n)),
      (∀ W Q, est W Q ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (π : State (Occupation (Fin n))) (v : Fin n ⊕ Fin n → ℝ)
        (B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ),
        IsGaussianState π v B → IsPure π → W.PosSemidef → ((2:ℝ) • B-W).PosSemidef →
        0 ≤ t → 2*t+η ≤ 1/1800 →
        tvDist (Q : Measure _) (multivariateGaussian (WithLp.toLp 2 v) (B+W)) ≤ t →
        traceDist π.coefficients (est W Q).coefficients ≤ ENNReal.ofReal (450*(2*t+η)) := AgnGaussTomo.CalibratedPure.decoder_theorem n η hη
