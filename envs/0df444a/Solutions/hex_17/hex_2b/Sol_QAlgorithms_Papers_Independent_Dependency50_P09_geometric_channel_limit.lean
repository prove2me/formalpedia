-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P09.geometric_channel_limit
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:49:51.439304+00:00
-- url     : https://prove2.me/submissions/abce1545-2b36-474c-8ead-6474558f3a05

import Theorems.hex_47.hex_c5.Thm_QAlgorithms_Papers_Independent_Dependency50_P09_geometric_state_continuity

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder Topology Kronecker MatrixOrder Matrix.Norms.L2Operator
open Set Filter Matrix Real QAlgorithms QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open QAlgorithms.Papers.Independent.Information100.P69 (CP)
open QAlgorithms.Papers.Independent.Information100.P34 (choi fromChoi)

attribute [local instance] Classical.propDecidable Classical.decEq

section MatrixLemmas

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma geo_cfc_cont {A : Matrix I I ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact (finite_range _).continuousOn _

private lemma geo_cfc_mul {A : Matrix I I ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A :=
  (cfc_mul f g A (geo_cfc_cont hA _) (geo_cfc_cont hA _)).symm

private lemma geo_cfc_psd (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hf i

private lemma geo_cfc_pd (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (cfc f A).PosDef := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply (Unitary.isUnit_coe (U := hA.eigenvectorUnitary)).posDef_star_right_conjugate_iff.mpr
  apply Matrix.PosDef.diagonal
  intro i
  exact Complex.zero_lt_real.mpr (hf i)

/-- Finite spectra allow one interpolating polynomial on both spectra. -/
private lemma geo_cfc_intertwine {A B L : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A * L = L * B) (f : ℝ → ℝ) : cfc f A * L = L * cfc f B := by
  let s := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues
  let q := Lagrange.interpolate s id f
  have hq {x : ℝ} (hx : x ∈ s) : f x = q.eval x :=
    (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx).symm
  have h₁ : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A hA.isSelfAdjoint]
    apply cfc_congr
    rw [hA.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hq (by simp [s])
  have h₂ : cfc f B = Polynomial.aeval B q := by
    rw [← cfc_polynomial q B hB.isSelfAdjoint]
    apply cfc_congr
    rw [hB.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hq (by simp [s])
  rw [h₁, h₂]
  have hp (n : ℕ) : A^n * L = L * B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc]
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
      one_mul, Algebra.mul_smul_comm, hp]

private def geoRoot (A : Matrix I I ℂ) : Matrix I I ℂ := cfc Real.sqrt A
private def geoKerProj (A : Matrix I I ℂ) : Matrix I I ℂ := cfc (fun x : ℝ => if x = 0 then 1 else 0) A

private lemma geo_root_psd {A : Matrix I I ℂ} (hA : A.PosSemidef) : (geoRoot A).PosSemidef :=
  geo_cfc_psd A hA.isHermitian _ fun _ => Real.sqrt_nonneg _

private lemma geo_root_sq {A : Matrix I I ℂ} (hA : A.PosSemidef) : geoRoot A * geoRoot A = A := by
  unfold geoRoot
  rw [geo_cfc_mul hA.isHermitian]
  nth_rw 2 [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  apply cfc_congr
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)

private lemma geo_root_eq {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    geoRoot A = supportPower A (1/2) := by
  unfold geoRoot supportPower
  apply cfc_congr
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  dsimp only
  split_ifs with h
  · simp [h]
  · exact Real.sqrt_eq_rpow _

private lemma geo_ker_psd {A : Matrix I I ℂ} (hA : A.IsHermitian) : (geoKerProj A).PosSemidef :=
  geo_cfc_psd A hA _ fun _ => by split <;> norm_num

private lemma geo_ker_sq {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    geoKerProj A * geoKerProj A = geoKerProj A := by
  unfold geoKerProj
  rw [geo_cfc_mul hA]
  apply cfc_congr
  intro x _
  dsimp only
  split_ifs <;> norm_num

private lemma geo_ker_le_one {A : Matrix I I ℂ} (hA : A.IsHermitian) : geoKerProj A ≤ 1 := by
  unfold geoKerProj
  apply (cfc_le_one_iff _ A (geo_cfc_cont hA _) hA.isSelfAdjoint).mpr
  intro x hx
  split <;> norm_num

private lemma geo_mul_ker {A : Matrix I I ℂ} (hA : A.IsHermitian) : A * geoKerProj A = 0 := by
  calc
    _ = cfc (fun x : ℝ => x * (if x = 0 then 1 else 0)) A := by
      rw [← geo_cfc_mul hA, cfc_id' ℝ A hA.isSelfAdjoint]
      rfl
    _ = 0 := by
      rw [← cfc_const_zero ℝ A]
      exact cfc_congr fun x _ => by split <;> simp_all

private lemma geo_root_mul_ker {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    geoRoot A * geoKerProj A = 0 := by
  rw [geoRoot, geoKerProj, geo_cfc_mul hA, ← cfc_const_zero ℝ A]
  exact cfc_congr fun x _ => by split <;> simp_all

private lemma geo_ker_mul_root {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    geoKerProj A * geoRoot A = 0 := by
  simpa [Matrix.conjTranspose_mul, (geo_root_psd hA).isHermitian.eq,
    (geo_ker_psd hA.isHermitian).isHermitian.eq] using
    congrArg Matrix.conjTranspose (geo_root_mul_ker hA.isHermitian)

private lemma geo_ker_fixed {A : Matrix I I ℂ} (hA : A.IsHermitian) {v : I → ℂ} (hv : A *ᵥ v = 0) :
    geoKerProj A *ᵥ v = v := by
  have hsplit : supportPower A (-1) * A + geoKerProj A = 1 := by
    have hmul : supportPower A (-1) * A = cfc (fun x : ℝ => (if x = 0 then 0 else x^(-1 : ℝ)) * x) A := by
      rw [← geo_cfc_mul hA, cfc_id' ℝ A hA.isSelfAdjoint]
      rfl
    rw [hmul, geoKerProj, ← cfc_add A _ _ (geo_cfc_cont hA _) (geo_cfc_cont hA _),
      ← cfc_const_one ℝ A]
    apply cfc_congr
    intro x _
    dsimp only
    split_ifs with hx
    · simp [hx]
    · rw [Real.rpow_neg_one, inv_mul_cancel₀ hx, add_zero]
  have hv' := congrArg (fun M : Matrix I I ℂ => M *ᵥ v) hsplit
  simpa [add_mulVec, ← mulVec_mulVec, hv] using hv'

private lemma geo_support_iff {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) :
    SupportIncluded ρ σ ↔ geoKerProj σ * geoRoot ρ = 0 := by
  have hr := (geo_root_psd hρ).isHermitian.eq
  have hk := (geo_ker_psd hσ).isHermitian.eq
  have hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker (geoRoot ρ).mulVecLin := by
    have hh := Matrix.ker_mulVecLin_conjTranspose_mul_self (geoRoot ρ)
    rwa [hr, geo_root_sq hρ] at hh
  have hflip : geoKerProj σ * geoRoot ρ = 0 ↔ geoRoot ρ * geoKerProj σ = 0 := by
    constructor <;> intro h <;> simpa [Matrix.conjTranspose_mul, hr, hk] using congrArg Matrix.conjTranspose h
  rw [hflip]
  unfold SupportIncluded
  rw [hker]
  change (∀ v : I → ℂ, v ∈ LinearMap.ker σ.mulVecLin →
    v ∈ LinearMap.ker (geoRoot ρ).mulVecLin) ↔ _
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact h _ (by rw [Matrix.mulVec_mulVec, geo_mul_ker hσ, Matrix.zero_mulVec])
  · intro h v hv
    rw [← geo_ker_fixed hσ hv, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

private lemma geo_aug_pd {ρ C : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hC : C.PosDef) :
    (geoRoot ρ * C * geoRoot ρ + geoKerProj ρ).PosDef := by
  let R := geoRoot ρ
  let K := geoKerProj ρ
  have hR : R.IsHermitian := (geo_root_psd hρ).isHermitian
  have hK : K.PosSemidef := geo_ker_psd hρ.isHermitian
  have hX : (R * C * R).PosSemidef := by
    simpa only [hR.eq] using hC.posSemidef.conjTranspose_mul_mul_same R
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(hX.add hK).isHermitian, ?_⟩
  intro v hv
  rw [Matrix.add_mulVec, dotProduct_add]
  have hq : star v ⬝ᵥ (R * C * R) *ᵥ v = star (R *ᵥ v) ⬝ᵥ C *ᵥ (R *ᵥ v) := by
    simp only [← Matrix.mulVec_mulVec, Matrix.star_mulVec, dotProduct_mulVec, hR.eq]
  rw [hq]
  by_cases h : R *ᵥ v = 0
  · have hρv : ρ *ᵥ v = 0 := by
      rw [← geo_root_sq hρ, ← Matrix.mulVec_mulVec]
      simp [show geoRoot ρ *ᵥ v = 0 from h]
    rw [geo_ker_fixed hρ.isHermitian hρv, h]
    simpa using (dotProduct_star_self_pos_iff.mpr hv)
  · exact add_pos_of_pos_of_nonneg (hC.dotProduct_mulVec_pos h) (hK.dotProduct_mulVec_nonneg v)

private def geoWeight {B : Matrix I I ℂ} (hB : B.IsHermitian) (ρ : Matrix I I ℂ) (i : I) : ℝ :=
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  (Uᴴ * ρ * U) i i |>.re

private lemma geo_weight_nonneg {B ρ : Matrix I I ℂ} (hB : B.IsHermitian)
    (hρ : ρ.PosSemidef) (i : I) : 0 ≤ geoWeight hB ρ i :=
  (Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same
    (hB.eigenvectorUnitary : Matrix I I ℂ)).diag_nonneg).1

private lemma geo_trace_cfc {B : Matrix I I ℂ} (hB : B.IsHermitian)
    (ρ : Matrix I I ℂ) (f : ℝ → ℝ) :
    (ρ * cfc f B).trace.re = ∑ i, geoWeight hB ρ i * f (hB.eigenvalues i) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ))
  change (ρ * (U * D * Uᴴ)).trace.re = _
  have heq : ρ * (U * D * Uᴴ) = (ρ * U * D) * Uᴴ := by simp only [mul_assoc]
  rw [heq, Matrix.trace_mul_comm (ρ * U * D) Uᴴ,
    show Uᴴ * (ρ * U * D) = (Uᴴ * ρ * U) * D by simp only [mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, D, Matrix.mul_diagonal, geoWeight, U]
  simp [Complex.mul_re]

private lemma geo_weights_sum {B ρ : Matrix I I ℂ} (hB : B.IsHermitian)
    (hρ : IsDensityMatrix ρ) : ∑ i, geoWeight hB ρ i = 1 := by
  have h := geo_trace_cfc hB ρ (fun _ => 1)
  rw [cfc_const_one ℝ B, mul_one, hρ.2] at h
  simpa using h.symm

private lemma geo_moment_pos {B ρ : Matrix I I ℂ} (hB : B.PosDef) (hρ : IsDensityMatrix ρ)
    (r : ℝ) : 0 < (ρ * cfc (fun x : ℝ => x^r) B).trace.re := by
  rw [geo_trace_cfc hB.isHermitian]
  obtain ⟨i, hi, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := geoWeight hB.isHermitian ρ) (by rw [geo_weights_sum hB.isHermitian hρ]; norm_num)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (geo_weight_nonneg hB.isHermitian hρ.1 j)
      (Real.rpow_nonneg (hB.eigenvalues_pos j).le _))
    ⟨i, hi, mul_pos (lt_of_le_of_ne (geo_weight_nonneg hB.isHermitian hρ.1 i) hw.symm)
      (Real.rpow_pos_of_pos (hB.eigenvalues_pos i) _)⟩

private def geoInvShift (σ : Matrix I I ℂ) (e : ℝ) : Matrix I I ℂ :=
  cfc (fun x : ℝ => (x+e)⁻¹) σ

private def geoAug (ρ C : Matrix I I ℂ) : Matrix I I ℂ :=
  geoRoot ρ * C * geoRoot ρ + geoKerProj ρ

private lemma geo_invShift_pd {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) {e : ℝ} (he : 0 < e) :
    (geoInvShift σ e).PosDef :=
  geo_cfc_pd _ hσ.isHermitian _ fun i => inv_pos.mpr (add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he)

private lemma geo_shift_cfc {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) (e : ℝ) :
    cfc (fun x : ℝ => x+e) σ = σ + (e : ℂ) • 1 := by
  rw [cfc_add_const e (fun x : ℝ => x) σ, cfc_id' ℝ σ hσ.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- The power in the regularized definition is computed on the fixed eigenbasis of σ. -/
private lemma geo_shift_power {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) (e t : ℝ) :
    supportPower (σ + (e : ℂ) • 1) t =
      cfc (fun x : ℝ => if x+e = 0 then 0 else (x+e)^t) σ := by
  rw [← geo_shift_cfc hσ.isHermitian e, supportPower]
  symm
  apply cfc_comp' (fun x : ℝ => if x = 0 then 0 else Real.rpow x t) (fun x : ℝ => x+e) σ
    _ (geo_cfc_cont hσ.isHermitian _) hσ.isHermitian.isSelfAdjoint
  rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact ((finite_range _).image _).continuousOn _

private lemma geo_shift_sq {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) {e : ℝ} (he : 0 < e) :
    let T := σ + (e : ℂ) • 1
    let S := supportPower T (-1/2)
    S.IsHermitian ∧ S*S = geoInvShift σ e ∧ S*T*S = 1 := by
  let T := σ + (e : ℂ) • 1
  let S := supportPower T (-1/2)
  change S.IsHermitian ∧ S*S = geoInvShift σ e ∧ S*T*S = 1
  let f := fun x : ℝ => if x+e = 0 then 0 else (x+e)^(-1/2 : ℝ)
  have hS : S = cfc f σ := geo_shift_power hσ e (-1/2)
  have hT : T = cfc (fun x : ℝ => x+e) σ := (geo_shift_cfc hσ.isHermitian e).symm
  have hspec : ∀ x ∈ spectrum ℝ σ, 0 < x+e := by
    rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he
  have hsquare (x : ℝ) (hx : 0 < x+e) : f x * f x = (x+e)⁻¹ := by
    rw [show f x = (x+e)^(-1/2 : ℝ) by simp [f, hx.ne'], ← Real.rpow_add hx,
      show (-1/2 : ℝ) + (-1/2) = -1 by norm_num, Real.rpow_neg_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    exact (geo_cfc_psd σ hσ.isHermitian f (fun i => by
      have hpos := add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he
      simpa only [f, if_neg hpos.ne'] using (Real.rpow_nonneg hpos.le (-1/2 : ℝ)))).isHermitian
  · rw [hS, geo_cfc_mul hσ.isHermitian, geoInvShift]
    exact cfc_congr fun x hx => hsquare x (hspec x hx)
  · rw [hS, hT, geo_cfc_mul hσ.isHermitian, geo_cfc_mul hσ.isHermitian,
      ← cfc_const_one ℝ σ]
    apply cfc_congr
    intro x hx
    change f x * (x+e) * f x = 1
    rw [mul_right_comm, hsquare x (hspec x hx), inv_mul_cancel₀ (hspec x hx).ne']

/-- The regularized trace is a spectral moment weighted by the state. -/
private lemma geo_trace_regular {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {e : ℝ} (he : 0 < e) (r : ℝ) :
    let T := σ + (e : ℂ) • 1
    let S := supportPower T (-1/2)
    (T * supportPower (S * ρ * S) (1+r)).trace.re =
      (ρ * cfc (fun x : ℝ => x^r) (geoAug ρ (geoInvShift σ e))).trace.re := by
  let T := σ + (e : ℂ) • 1
  let S := supportPower T (-1/2)
  let R := geoRoot ρ
  let K := geoKerProj ρ
  let B := geoAug ρ (geoInvShift σ e)
  let A := S * R
  let Y := S * ρ * S
  change (T * supportPower Y (1+r)).trace.re = (ρ * cfc (fun x : ℝ => x^r) B).trace.re
  obtain ⟨hS, hSq, hSTS⟩ := geo_shift_sq hσ he
  change S.IsHermitian at hS
  change S*S = _ at hSq
  change S*T*S = 1 at hSTS
  have hR : Rᴴ = R := (geo_root_psd hρ).isHermitian.eq
  have hRR : R * R = ρ := geo_root_sq hρ
  have hA : Aᴴ = R * S := by simp [A, Matrix.conjTranspose_mul, hS.eq, hR]
  have hY : Y = A*Aᴴ := by rw [hA]; simp only [Y, A, ← hRR, mul_assoc]
  have hB : B = Aᴴ*A + K := by
    rw [hA]; dsimp [A, B, K, geoAug]; rw [← hSq]; simp only [R, mul_assoc]
  have hTY : Aᴴ*T*A = ρ := by
    rw [hA, ← hRR]; dsimp [A]
    calc
      R * S * T * (S * R) = R * (S * T * S) * R := by simp only [mul_assoc]
      _ = _ := by rw [hSTS, mul_one]
  have hAY : Aᴴ * Y = B * Aᴴ := by
    rw [hY, hB, add_mul, hA, ← mul_assoc K, geo_ker_mul_root hρ, zero_mul, add_zero]
    simp only [mul_assoc]
  have hY' : Y.IsHermitian := hY ▸ (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  have hB' : B.IsHermitian := (geo_aug_pd hρ (geo_invShift_pd hσ he)).isHermitian
  let g := fun x : ℝ => x^r
  have hpow : supportPower Y (1+r) = Y * cfc g Y := by
    unfold supportPower
    calc
      _ = cfc (fun x : ℝ => x * g x) Y := by
        apply cfc_congr
        rw [hY'.spectrum_real_eq_range_eigenvalues]
        have hYpsd : Y.PosSemidef := hY ▸ Matrix.posSemidef_self_mul_conjTranspose A
        rintro _ ⟨i, rfl⟩
        have hnon := hYpsd.eigenvalues_nonneg i
        rcases hnon.eq_or_lt with hzero | hpos
        · simp [← hzero]
        · simp only [if_neg hpos.ne', g]
          change (hY'.eigenvalues i) ^ (1+r : ℝ) = _
          rw [Real.rpow_add hpos, Real.rpow_one]
      _ = _ := by rw [← geo_cfc_mul hY', cfc_id' ℝ Y hY'.isSelfAdjoint]
  have hinter := geo_cfc_intertwine hB' hY' hAY.symm g
  rw [hpow, show Y * cfc g Y = A * (Aᴴ * cfc g Y) by rw [hY, mul_assoc], ← hinter]
  congr 1
  calc
    _ = (T * A * cfc g B * Aᴴ).trace := by simp only [mul_assoc]
    _ = (Aᴴ * (T * A * cfc g B)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hTY]

private def geoInvSupported (σ : Matrix I I ℂ) (e : ℝ) : Matrix I I ℂ :=
  cfc (fun x : ℝ => if x = 0 then 1 else (x+e)⁻¹) σ

private lemma geo_invSupported_pd {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) {e : ℝ} (he : 0 ≤ e) :
    (geoInvSupported σ e).PosDef := by
  refine geo_cfc_pd _ hσ.isHermitian _ fun i => ?_
  split_ifs with hi
  · exact zero_lt_one
  · exact inv_pos.mpr (add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (hσ.eigenvalues_nonneg i) (Ne.symm hi)) he)

private lemma geo_invSupported_lim {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) :
    ContinuousAt (geoInvSupported σ) 0 := by
  change ContinuousAt (fun e : ℝ => cfc (fun x : ℝ => if x = 0 then 1 else (x+e)⁻¹) σ) 0
  simp only [hσ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
  apply Continuous.continuousAt (continuous_id.matrix_diagonal) |>.comp
  apply continuousAt_pi.mpr
  intro i
  change ContinuousAt (fun e : ℝ => ((if hσ.eigenvalues i = 0 then 1 else
    (hσ.eigenvalues i+e)⁻¹ : ℝ) : ℂ)) 0
  by_cases hi : hσ.eigenvalues i = 0
  · simpa [hi] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) 0)
  · simp only [hi, if_false]
    apply Complex.continuous_ofReal.continuousAt.comp
    exact (continuousAt_const.add continuousAt_id).inv₀ (by simpa using hi)

private lemma geo_inv_shift_eq {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) (e : ℝ) :
    geoInvShift σ e = geoInvSupported σ e + (e⁻¹-1) • geoKerProj σ := by
  unfold geoInvShift geoInvSupported geoKerProj
  rw [← cfc_const_mul _ _ σ (geo_cfc_cont hσ _), ← cfc_add σ _ _ (geo_cfc_cont hσ _) (geo_cfc_cont hσ _)]
  · apply cfc_congr
    intro x _
    dsimp only
    split_ifs with hx
    · simp [hx]
    · ring

private lemma geo_inv_at_zero {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) :
    geoInvSupported σ 0 = supportPower σ (-1) + geoKerProj σ := by
  rw [geoInvSupported, supportPower, geoKerProj,
    ← cfc_add σ _ _ (geo_cfc_cont hσ _) (geo_cfc_cont hσ _)]
  apply cfc_congr
  intro x _
  dsimp only
  split_ifs <;> simp [Real.rpow_neg_one]

/-- Under support inclusion the singular inverse term vanishes between the square roots. -/
private lemma geo_aug_lim {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian)
    (hincl : SupportIncluded ρ σ) :
    Tendsto (fun e => geoAug ρ (geoInvShift σ e)) (𝓝[>] (0 : ℝ))
      (𝓝 (geoAug ρ (geoInvSupported σ 0))) := by
  have heq := (geo_support_iff hρ hσ).mp hincl
  have hcont : ContinuousAt (fun e => geoAug ρ (geoInvSupported σ e)) 0 :=
    ((continuousAt_const.mul (geo_invSupported_lim hσ)).mul continuousAt_const).add continuousAt_const
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  exact Eventually.of_forall fun e => by
    simp only [geoAug, geo_inv_shift_eq hσ e, mul_add, add_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc, heq, mul_zero, smul_zero, add_zero]

private lemma geo_cfc_lim {B : ℝ → Matrix I I ℂ} {B₀ : Matrix I I ℂ}
    (hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 B₀)) (hp₀ : B₀.PosDef)
    (hp : ∀ᶠ e in 𝓝[>] (0 : ℝ), (B e).PosDef) (r : ℝ) :
    Tendsto (fun e => cfc (fun x : ℝ => x^r) (B e)) (𝓝[>] (0 : ℝ))
      (𝓝 (cfc (fun x : ℝ => x^r) B₀)) := by
  have hsp : spectrum ℝ B₀ ⊆ Ioi 0 := by
    rw [hp₀.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hp₀.eigenvalues_pos i
  obtain ⟨K, hK, hK₁, hK₂⟩ := exists_compact_between (spectrum.isCompact B₀) isOpen_Ioi hsp
  have hN := (upperHemicontinuous_spectrum ℝ (Matrix I I ℂ)).upperHemicontinuousAt B₀
    (interior K) (mem_nhdsSet_iff_forall.mpr fun _ hx => isOpen_interior.mem_nhds (hK₁ hx))
  exact hB.cfc hK _ ((hB.eventually hN).mono fun _ he => (subset_of_mem_nhdsSet he).trans interior_subset)
    (hp.mono fun _ he => he.isHermitian.isSelfAdjoint) (hK₁.trans interior_subset)
    hp₀.isHermitian.isSelfAdjoint (fun x hx =>
      (Real.continuousAt_rpow_const x r (Or.inl (show 0 < x from hK₂ hx).ne')).continuousWithinAt)

omit [DecidableEq I] in
private lemma geo_trace_cont : Continuous (fun A : Matrix I I ℂ => A.trace.re) := by
  unfold Matrix.trace Matrix.diag
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_apply_apply i i)

private lemma geo_logExt_coe {x : ℝ} (hx : 0 < x) :
    logExt (x : EReal) = (Real.logb 2 x : EReal) := by
  simp [logExt, not_le.mpr hx]

private def geoMoment (ρ B : Matrix I I ℂ) (r : ℝ) : ℝ :=
  (ρ * cfc (fun x : ℝ => x^r) B).trace.re

private lemma geoD_of_limit [Nonempty I] {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : σ.PosSemidef) (r : ℝ) {a : EReal}
    (hlim : Tendsto (fun e => ((Real.logb 2 (geoMoment ρ (geoAug ρ (geoInvShift σ e)) r) / r : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 a)) : geometricD (1+r) ρ σ = a := by
  unfold geometricD
  refine (hlim.congr' ?_).liminf_eq
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
  have htrace := geo_trace_regular hρ.1 hσ he r
  dsimp only at htrace ⊢
  have hm : 0 < geoMoment ρ (geoAug ρ (geoInvShift σ e)) r :=
    geo_moment_pos (geo_aug_pd hρ.1 (geo_invShift_pd hσ he)) hρ r
  rw [show 1+r-1 = r by ring, htrace]
  change _ = _ * logExt (geoMoment ρ (geoAug ρ (geoInvShift σ e)) r : EReal)
  rw [geo_logExt_coe hm, ← EReal.coe_mul]
  congr 1
  ring

private lemma geoD_support [Nonempty I] {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : σ.PosSemidef) (hincl : SupportIncluded ρ σ) (r : ℝ) :
    let B := geoAug ρ (geoInvSupported σ 0)
    geometricD (1+r) ρ σ = ((Real.logb 2 (geoMoment ρ B r) / r : ℝ) : EReal) := by
  let B := geoAug ρ (geoInvSupported σ 0)
  have hB : B.PosDef := geo_aug_pd hρ.1 (geo_invSupported_pd hσ le_rfl)
  have hP : ∀ᶠ e in 𝓝[>] (0 : ℝ), (geoAug ρ (geoInvShift σ e)).PosDef := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with _ he
    exact geo_aug_pd hρ.1 (geo_invShift_pd hσ he)
  have hL := geo_cfc_lim (geo_aug_lim hρ.1 hσ.isHermitian hincl) hB hP r
  have hM : Tendsto (fun e => geoMoment ρ (geoAug ρ (geoInvShift σ e)) r)
      (𝓝[>] (0 : ℝ)) (𝓝 (geoMoment ρ B r)) :=
    geo_trace_cont.continuousAt.tendsto.comp (tendsto_const_nhds.mul hL)
  have hPos := geo_moment_pos hB hρ r
  exact geoD_of_limit hρ hσ r (EReal.tendsto_coe.mpr
    (((Real.continuousAt_logb (b := 2) hPos.ne').tendsto.comp hM).div_const r))

private lemma geo_bs_support {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hincl : SupportIncluded ρ σ) :
    let B := geoAug ρ (geoInvSupported σ 0)
    bsD ρ σ = ((ρ * cfc (Real.logb 2) B).trace.re : EReal) := by
  let R := geoRoot ρ
  let K := geoKerProj ρ
  let P := 1-K
  let X := R * supportPower σ (-1) * R
  let B := geoAug ρ (geoInvSupported σ 0)
  have hR : Rᴴ = R := (geo_root_psd hρ).isHermitian.eq
  have hXR : X.IsHermitian := by
    have hC : (supportPower σ (-1)).PosSemidef := by
      apply geo_cfc_psd _ hσ.isHermitian
      intro i
      change 0 ≤ (if hσ.isHermitian.eigenvalues i = 0 then 0 else (hσ.isHermitian.eigenvalues i)^(-1 : ℝ))
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (hσ.eigenvalues_nonneg i) _
    exact (by simpa only [hR] using (hC.conjTranspose_mul_mul_same R).isHermitian)
  have hB : B.PosDef := geo_aug_pd hρ (geo_invSupported_pd hσ le_rfl)
  have hBX : B = X + K := by
    simp only [B, geoAug, geo_inv_at_zero hσ.isHermitian, mul_add, add_mul,
      mul_assoc, (geo_support_iff hρ hσ.isHermitian).mp hincl, mul_zero, add_zero, X, R, K]
  have hKmul : K*K = K := geo_ker_sq hρ.isHermitian
  have hXP : X * P = P * B := by
    have hXK : X*K = 0 := by simp only [X, mul_assoc, R, K, geo_root_mul_ker hρ.isHermitian, mul_zero]
    have hKX : K*X = 0 := by simp only [X, ← mul_assoc, R, K, geo_ker_mul_root hρ, zero_mul]
    simp only [P, hBX, mul_sub, sub_mul, mul_add, one_mul, mul_one, hXK, hKX, hKmul, sub_zero, sub_self, add_zero]
  have hPρ : P*ρ = ρ := by
    rw [show ρ = R*R from (geo_root_sq hρ).symm]
    simp only [P, sub_mul, one_mul, ← mul_assoc, R, K, geo_ker_mul_root hρ, sub_zero]
  have hρP : ρ*P = ρ := by
    rw [show ρ = R*R from (geo_root_sq hρ).symm]
    simp only [P, mul_sub, mul_one, mul_assoc, R, K, geo_root_mul_ker hρ.isHermitian, mul_zero, sub_zero]
  have hInt := geo_cfc_intertwine hXR hB.isHermitian hXP (Real.logb 2)
  change bsD ρ σ = _
  rw [bsD, if_pos hincl, ← geo_root_eq hρ]
  change ((ρ * cfc (Real.logb 2) X).trace.re : EReal) = _
  congr 2
  calc
    _ = ((P*ρ)*cfc (Real.logb 2) X).trace := by rw [hPρ]
    _ = (ρ * cfc (Real.logb 2) X * P).trace := (Matrix.trace_mul_cycle _ _ _).symm
    _ = (ρ * (P * cfc (Real.logb 2) B)).trace := by rw [mul_assoc, hInt]
    _ = _ := by rw [← mul_assoc, hρP]

private lemma geo_trace_prod_nonneg {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  calc
    0 ≤ ∑ i, geoWeight hB.isHermitian A i * hB.isHermitian.eigenvalues i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (geo_weight_nonneg hB.isHermitian hA i) (hB.eigenvalues_nonneg i)
    _ = (A * cfc (fun x : ℝ => x) B).trace.re := (geo_trace_cfc hB.isHermitian A (fun x : ℝ => x)).symm
    _ = _ := by rw [cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]

private lemma traceProd_mono {W A B : Matrix I I ℂ} (hW : W.PosSemidef) (h : A ≤ B) :
    (W * A).trace.re ≤ (W * B).trace.re := by
  have hh := geo_trace_prod_nonneg hW (Matrix.le_iff.mp h)
  simpa only [mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using hh

omit [DecidableEq I] in
private lemma sandwich_mono {A B : Matrix I I ℂ} (R : Matrix I I ℂ) (h : A ≤ B) :
    Rᴴ * A * R ≤ Rᴴ * B * R := by
  apply Matrix.le_iff.mpr
  simpa only [mul_sub, sub_mul] using (Matrix.le_iff.mp h).conjTranspose_mul_mul_same R

private lemma cfc_neg_power_anti {A B : Op I} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ B) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 0) :
    cfc (fun x : ℝ => x^t) B ≤ cfc (fun x : ℝ => x^t) A := by
  rw [← CFC.rpow_eq_cfc_real hB.posSemidef.nonneg, ← CFC.rpow_eq_cfc_real hA.posSemidef.nonneg,
    ← show (-1 : ℝ) * (-t) = t by ring,
    ← CFC.rpow_rpow B (-1) (-t) (by norm_num) hB.isStrictlyPositive,
    ← CFC.rpow_rpow A (-1) (-t) (by norm_num) hA.isStrictlyPositive]
  exact CFC.rpow_le_rpow ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (CStarAlgebra.rpow_neg_one_le_rpow_neg_one hAB hA.isStrictlyPositive)

private lemma cfc_pos_power_mono {A B : Op I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cfc (fun x : ℝ => x^t) A ≤ cfc (fun x : ℝ => x^t) B := by
  rw [← CFC.rpow_eq_cfc_real hA.nonneg, ← CFC.rpow_eq_cfc_real hB.nonneg]
  exact CFC.rpow_le_rpow ht hAB

end MatrixLemmas

private lemma liminf_eq_iSup_pos {f : ℝ → EReal} (hf : AntitoneOn f (Ioi 0)) :
    liminf f (𝓝[>] (0 : ℝ)) = ⨆ e : Ioi (0 : ℝ), f e := by
  rw [(nhdsGT_basis (0 : ℝ)).liminf_eq_iSup_iInf]
  apply le_antisymm
  · apply iSup₂_le
    intro r hr
    obtain ⟨e, he⟩ := exists_between hr
    exact (iInf₂_le e he).trans (le_iSup (fun e : Ioi (0 : ℝ) => f e) ⟨e, he.1⟩)
  · apply iSup_le
    intro e
    refine le_iSup₂_of_le (e : ℝ) e.2 (le_iInf₂ fun i hi => ?_)
    exact hf hi.1 e.2 hi.2.le

section ChannelLift

private lemma id_tensor_kraus {R I J : Type} [Fintype R] [Fintype I] [Fintype J] [DecidableEq R]
    {m : ℕ} (K : Fin m → Matrix J I ℂ) (X : Op (R × I)) :
    idTensorSuperop (krausApply K) X =
      krausApply (fun k => Matrix.kronecker (1 : Op R) (K k)) X := by
  ext ⟨a,j⟩ ⟨b,j'⟩
  simp only [idTensorSuperop, krausApply, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  let L := Matrix.kronecker (1 : Op R) (K k)
  have hleft (c : R) (i : I) : (L * X) (a,j) (c,i) = ∑ l, K k j l * X (a,l) (c,i) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [L, Matrix.one_apply, ite_mul, Finset.sum_ite_eq', eq_comm (a := a)]
  change ((K k * Matrix.of (fun i i' => X (a,i) (b,i'))) * (K k)ᴴ) j j' = (L * X * Lᴴ) (a,j) (b,j')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hleft, conjTranspose_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [L, Matrix.one_apply, apply_ite, eq_comm (a := b)]

private lemma tensor_cp_pos {R I J : Type} [Fintype R] [Fintype I] [Fintype J] [DecidableEq R]
    {N : Superop I J} (hN : CP N) {X : Op (R × I)} (hX : X.PosSemidef) :
    (idTensorSuperop N X).PosSemidef := by
  obtain ⟨m, K, hK⟩ := hN
  rw [show N = krausApply K from funext hK, id_tensor_kraus]
  exact Matrix.posSemidef_sum _ fun i _ => hX.mul_mul_conjTranspose_same _

private lemma kraus_trace_eq {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    (K : R → Matrix J I ℂ) (X : Op I) :
    (krausApply K X).trace = (X * ∑ k, (K k)ᴴ * K k).trace := by
  simp only [krausApply, Matrix.trace_sum, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.trace_mul_comm (K k * X) (K k)ᴴ, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm ((K k)ᴴ * K k) X]

private lemma lifted_kraus_sum {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    {m : ℕ} {K : Fin m → Matrix J I ℂ} (hK : IsKrausFamily K) :
    IsKrausFamily (fun k => Matrix.kronecker (1 : Op R) (K k)) := by
  unfold IsKrausFamily at hK ⊢
  rw [← Matrix.one_kronecker_one (m := R) (n := I) (α := ℂ)]
  change ∑ k, ((1 : Op R) ⊗ₖ K k)ᴴ * ((1 : Op R) ⊗ₖ K k) = (1 : Op R) ⊗ₖ (1 : Op I)
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  rw [← Matrix.sum_apply, hK]

private lemma tensor_density {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    {N : Superop I J} (hN : IsChannel N) {X : Op (R × I)} (hX : IsDensityMatrix X) :
    IsDensityMatrix (idTensorSuperop N X) := by
  obtain ⟨m, K, hK, hN⟩ := hN
  constructor
  · exact tensor_cp_pos ⟨m,K,hN⟩ hX.1
  · rw [show N = krausApply K from funext hN, id_tensor_kraus, kraus_trace_eq,
      show ∑ k, (Matrix.kronecker (1 : Op R) (K k))ᴴ * (Matrix.kronecker (1 : Op R) (K k)) = 1 from lifted_kraus_sum hK,
      mul_one, hX.2]

private lemma tensor_trace_bounded {I J : Type} [Fintype I] [Fintype J]
    {M : Superop I J} (hM : CP M) : ∃ T : ℝ, 0 ≤ T ∧
      ∀ {R : Type} [Fintype R] (X : Op (R × I)), IsDensityMatrix X →
        (idTensorSuperop M X).trace.re ≤ T := by
  obtain ⟨m, K, hK⟩ := hM
  let A : Op I := ∑ k, (K k)ᴴ * K k
  have hA : A.PosSemidef := Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self _
  let T := ∑ i, hA.isHermitian.eigenvalues i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i
  have hbound : A ≤ T • (1 : Op I) := by
    rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      ← show cfc (fun _ : ℝ => T) A = T • (1 : Op I) by rw [cfc_const T A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]]
    exact (cfc_le_iff _ _ A continuousOn_id continuousOn_const hA.isHermitian.isSelfAdjoint).mpr
      (by rintro x hx; rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
          obtain ⟨i,rfl⟩ := hx
          exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i))
  refine ⟨T, hT, fun {R} _ X hX => ?_⟩
  have hlift : Matrix.kronecker (1 : Op R) A ≤ T • (1 : Op (R × I)) := by
    have h := (Matrix.PosSemidef.one (n := R) (R := ℂ)).kronecker (Matrix.le_iff.mp hbound)
    apply Matrix.le_iff.mpr
    convert h using 1
    ext p q
    simp [mul_sub, mul_comm, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  have hsum : (∑ k, (Matrix.kronecker (1 : Op R) (K k))ᴴ * (Matrix.kronecker (1 : Op R) (K k))) = Matrix.kronecker (1 : Op R) A := by
    change ∑ k, ((1 : Op R) ⊗ₖ K k)ᴴ * ((1 : Op R) ⊗ₖ K k) = (1 : Op R) ⊗ₖ A
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum, A]
  rw [show M = krausApply K from funext hK, id_tensor_kraus, kraus_trace_eq, hsum]
  simpa only [Algebra.mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, hX.2, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one] using traceProd_mono hX.1 hlift

end ChannelLift

section StateLimit
variable {I : Type} [Fintype I]

private lemma moments_slope (w x : I → ℝ) (hsum : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) :
    Tendsto (fun r : ℝ => Real.logb 2 (∑ i, w i * (x i)^r) / r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (∑ i, w i * Real.logb 2 (x i))) := by
  let m (r : ℝ) := ∑ i, w i * (x i)^r
  have hzero : m 0 = 1 := by simpa [m] using hsum
  have hm : HasDerivAt m (∑ i, w i * Real.log (x i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((Real.hasStrictDerivAt_const_rpow (hx i) 0).hasDerivAt.const_mul (w i))
  have hlog := ((Real.hasDerivAt_log (show m 0 ≠ 0 by simp [hzero])).comp 0 hm).div_const (Real.log 2)
  have h : HasDerivAt (fun r => Real.logb 2 (m r)) (∑ i, w i * Real.logb 2 (x i)) 0 := by
    simpa only [Real.logb, Function.comp_apply, hzero, inv_one, one_mul, Finset.sum_div,
      mul_div_assoc] using hlog
  have ht := h.tendsto_slope
  rw [show slope (fun r => Real.logb 2 (m r)) 0 = (fun r => Real.logb 2 (m r) / r) by
    funext r
    rw [slope_def_field, sub_zero, hzero, Real.logb_one, sub_zero]] at ht
  exact ht

private lemma geo_moment_slope {A B : Op I} (hA : IsDensityMatrix A) (hB : B.PosDef) :
    Tendsto (fun r : ℝ => Real.logb 2 (geoMoment A B r) / r) (𝓝[≠] (0 : ℝ))
      (𝓝 (A * cfc (Real.logb 2) B).trace.re) := by
  simp_rw [geoMoment, geo_trace_cfc hB.isHermitian]
  exact moments_slope _ _ (geo_weights_sum hB.isHermitian hA) hB.eigenvalues_pos

private lemma orderOne_sub : Tendsto (fun a : ℝ => a - 1) orderOne (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · have h : Continuous (fun a : ℝ => a - 1) := by fun_prop
    simpa only [sub_self] using (h.continuousAt (x := 1)).tendsto.mono_left
      (show orderOne ≤ 𝓝 (1 : ℝ) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin (s := {a : ℝ | 0 < a ∧ a ≠ 1}) (a := 1)] with a ha
    exact sub_ne_zero.mpr ha.2

private lemma geo_supported_tendsto [Nonempty I] {A B : Op I}
    (hA : IsDensityMatrix A) (hB : B.PosSemidef) (hAB : SupportIncluded A B) :
    Tendsto (fun a : ℝ => geometricD a A B) orderOne (𝓝 (bsD A B)) := by
  rw [geo_bs_support hA.1 hB hAB]
  refine ((EReal.tendsto_coe.mpr (geo_moment_slope hA
    (geo_aug_pd hA.1 (geo_invSupported_pd hB le_rfl)))).comp orderOne_sub).congr (fun a => ?_)
  conv_rhs => rw [show a = 1 + (a - 1) by ring]
  exact (geoD_support hA hB hAB (a - 1)).symm

private lemma moments_jensen {w x : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) (δ : ℝ) :
    δ * (∑ i, w i * Real.logb 2 (x i)) ≤ Real.logb 2 (∑ i, w i * (x i)^δ) := by
  have h := (convexOn_exp : ConvexOn ℝ univ Real.exp).map_sum_le (t := Finset.univ) (w := w)
    (p := fun i => Real.log (x i) * δ) (fun i _ => hw i) hsum (by simp)
  simp only [smul_eq_mul] at h
  have hf : ∑ i, w i * Real.exp (Real.log (x i) * δ) = ∑ i, w i * (x i)^δ := by
    exact Finset.sum_congr rfl fun i _ => by rw [Real.rpow_def_of_pos (hx i)]
  rw [hf] at h
  have h' := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp] at h'
  have hL := Real.log_pos (show 1 < (2 : ℝ) by norm_num)
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  apply (div_le_div_iff_of_pos_right hL).mpr
  have heq : δ * (∑ i, w i * Real.log (x i)) = ∑ i, w i * (Real.log (x i) * δ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rwa [heq]

private lemma geo_supported_left [Nonempty I] {A B : Op I}
    (hA : IsDensityMatrix A) (hB : B.PosSemidef) (hAB : SupportIncluded A B)
    {a : ℝ} (ha : a < 1) : geometricD a A B ≤ bsD A B := by
  let C := geoAug A (geoInvSupported B 0)
  let hC : C.PosDef := geo_aug_pd hA.1 (geo_invSupported_pd hB le_rfl)
  rw [show a = 1 + (a - 1) by ring, geoD_support hA hB hAB, geo_bs_support hA.1 hB hAB,
    EReal.coe_le_coe_iff]
  change Real.logb 2 (geoMoment A C (a - 1)) / (a - 1) ≤ (A * cfc (Real.logb 2) C).trace.re
  rw [div_le_iff_of_neg (sub_neg.mpr ha), mul_comm]
  simpa only [geoMoment, geo_trace_cfc hC.isHermitian] using
    (moments_jensen (geo_weight_nonneg hC.isHermitian hA.1)
      (geo_weights_sum hC.isHermitian hA) hC.eigenvalues_pos (a - 1))

private lemma geo_regularized_bound [Nonempty I] {A B : Op I}
    (hA : IsDensityMatrix A) (hB : B.PosSemidef) {δ e : ℝ} (he : 0 < e)
    (hδ₁ : -1 ≤ δ) (hδ₂ : δ ≤ 1) (hδ : δ ≠ 0) :
    ((Real.logb 2 (geoMoment A (geoAug A (geoInvShift B e)) δ) / δ : ℝ) : EReal) ≤
      geometricD (1+δ) A B := by
  let C (s : ℝ) := geoAug A (geoInvShift B s)
  have hC (s : ℝ) (hs : 0 < s) : (C s).PosDef := geo_aug_pd hA.1 (geo_invShift_pd hB hs)
  let f (s : ℝ) : EReal := (Real.logb 2 (geoMoment A (C s) δ) / δ : ℝ)
  have hf : AntitoneOn f (Ioi 0) := by
    intro s hs t ht hst
    have hInv : geoInvShift B t ≤ geoInvShift B s := by
      exact (cfc_le_iff _ _ B (geo_cfc_cont hB.isHermitian _) (geo_cfc_cont hB.isHermitian _)
        hB.isHermitian.isSelfAdjoint).mpr (by
          rintro x hx
          rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
          obtain ⟨i,rfl⟩ := hx
          exact (inv_le_inv₀ (by linarith [hB.eigenvalues_nonneg i, show 0 < t from ht])
            (by linarith [hB.eigenvalues_nonneg i, show 0 < s from hs])).mpr (by linarith))
    have hCt : C t ≤ C s := by
      unfold C geoAug
      have h := sandwich_mono (geoRoot A) hInv
      rw [(geo_root_psd hA.1).isHermitian.eq] at h
      exact add_le_add_left h _
    change (f t) ≤ (f s)
    simp only [f, EReal.coe_le_coe_iff]
    rcases lt_or_gt_of_ne hδ with hn | hp
    · rw [div_le_div_right_of_neg hn]
      exact Real.logb_le_logb_of_le (by norm_num) (geo_moment_pos (hC s hs) hA δ)
        (traceProd_mono hA.1 (cfc_neg_power_anti (hC t ht) (hC s hs) hCt ⟨hδ₁,hn.le⟩))
    · rw [div_le_div_iff_of_pos_right hp]
      exact Real.logb_le_logb_of_le (by norm_num) (geo_moment_pos (hC t ht) hA δ)
        (traceProd_mono hA.1 (cfc_pos_power_mono (hC t ht).posSemidef (hC s hs).posSemidef hCt ⟨hp.le,hδ₂⟩))
  have hEq : geometricD (1+δ) A B = liminf f (𝓝[>] (0 : ℝ)) := by
    unfold geometricD
    apply Filter.liminf_congr
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    dsimp only
    rw [show 1+δ-1 = δ by ring, geo_trace_regular hA.1 hB hs δ]
    change _ * logExt (geoMoment A (C s) δ : EReal) = f s
    have hpos : 0 < geoMoment A (C s) δ := geo_moment_pos (hC s hs) hA δ
    rw [geo_logExt_coe hpos, ← EReal.coe_mul]
    congr 1
    ring
  rw [hEq, liminf_eq_iSup_pos hf]
  exact le_iSup (fun e : Ioi (0 : ℝ) => f e) ⟨e,he⟩

end StateLimit

section ChoiOrder
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
private lemma kraus_smul {R : Type} [Fintype R] (K : R → Matrix J I ℂ) (c : ℝ) (X : Op I) :
    krausApply K (c • X) = c • krausApply K X := by
  simp only [krausApply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [Fintype J] in
private lemma choi_kraus {m : ℕ} (K : Fin m → Matrix J I ℂ) :
    choi (krausApply K) = ∑ k, vecMulVec (fun p : I × J => K k p.2 p.1)
      (star (fun p : I × J => K k p.2 p.1)) := by
  ext p q
  simp only [choi, krausApply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_apply, Finset.sum_eq_single q.1]
  · rw [Matrix.mul_single_apply_same, mul_one]
    rfl
  · intro i _ hi
    have hz : (K k * Matrix.single p.1 q.1 (1 : ℂ)) p.2 i = 0 := by
      apply Matrix.mul_single_apply_of_ne
      exact hi
    rw [hz, zero_mul]
  · simp

omit [Fintype J] in
private lemma fromChoi_kraus {m : ℕ} (K : Fin m → Matrix J I ℂ) :
    fromChoi (choi (krausApply K)) = krausApply K := by
  funext X
  ext b b'
  rw [choi_kraus]
  simp only [fromChoi, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    krausApply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun (i : I) (j : I) => ∑ k : Fin m, X i j * (K k b i * star (K k b' j)))]
  calc
    _ = ∑ j : I, ∑ k : Fin m, ∑ i : I, X i j * (K k b i * star (K k b' j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm (f := fun (i : I) (k : Fin m) => X i j * (K k b i * star (K k b' j)))
    _ = ∑ k : Fin m, ∑ j : I, ∑ i : I, K k b i * X i j * star (K k b' j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring

private lemma fromChoi_cp {D : Op (I × J)} (hD : D.PosSemidef) : CP (fromChoi D) := by
  let e := Fintype.equivFin (I × J)
  let R := geoRoot D
  let K (k : Fin (Fintype.card (I × J))) : Matrix J I ℂ :=
    Matrix.of fun b a => R (a,b) (e.symm k)
  have hK : choi (krausApply K) = D := by
    rw [choi_kraus, ← geo_root_sq hD]
    ext p q
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, K, Matrix.of_apply, Matrix.mul_apply]
    rw [← e.symm.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    exact (geo_root_psd hD).isHermitian.apply _ _
  exact ⟨_, K, fun X => congrFun (hK ▸ fromChoi_kraus K) X⟩

private lemma choi_cp_psd {M : Superop I J} (hM : CP M) : (choi M).PosSemidef := by
  obtain ⟨m,K,hK⟩ := hM
  rw [show M = krausApply K from funext hK, choi_kraus]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_vecMulVec_self_star _

private lemma fromChoi_cp_eq {M : Superop I J} (hM : CP M) : fromChoi (choi M) = M := by
  obtain ⟨m,K,hK⟩ := hM
  rw [show M = krausApply K from funext hK, fromChoi_kraus]

private lemma lift_choi_le {N M : Superop I J} (hN : CP N) (hM : CP M) {c : ℝ}
    (h : choi N ≤ c • choi M) {R : Type} [Fintype R] {X : Op (R × I)}
    (hX : X.PosSemidef) : idTensorSuperop N X ≤ c • idTensorSuperop M X := by
  have hCP := fromChoi_cp (Matrix.le_iff.mp h)
  have hEq : fromChoi (c • choi M - choi N) = (fun Y => c • M Y - N Y) := by
    have hm := fromChoi_cp_eq hM
    have hn := fromChoi_cp_eq hN
    have heq : fromChoi (c • choi M - choi N) =
        (fun Y => c • fromChoi (choi M) Y - fromChoi (choi N) Y) := by
      funext Y
      ext b b'
      simp [fromChoi, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Complex.real_smul,
        mul_left_comm]
    rwa [hm, hn] at heq
  rw [hEq] at hCP
  apply Matrix.le_iff.mpr
  exact tensor_cp_pos hCP hX

private lemma support_of_le_smul {A : Type} [Fintype A] {P Q : Op A} {c : ℝ}
    (hP : P.PosSemidef) (h : P ≤ c • Q) : SupportIncluded P Q := by
  intro v hv
  have hQv : Q *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  apply LinearMap.mem_ker.mpr
  apply (hP.dotProduct_mulVec_zero_iff v).mp
  apply le_antisymm _ (hP.dotProduct_mulVec_nonneg v)
  have hh := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, hQv, smul_zero, zero_sub,
    dotProduct_neg, neg_nonneg] at hh
  exact hh

private lemma support_bound {A : Type} [Fintype A] [Nonempty A] {P Q : Op A}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (h : SupportIncluded P Q) :
    ∃ c : ℝ, 0 < c ∧ P ≤ c • Q := by
  let K := geoKerProj Q
  let Z := 1 - K
  have hK : K.PosSemidef := geo_ker_psd hQ.isHermitian
  have hZ : Z.IsHermitian := Matrix.isHermitian_one.sub hK.isHermitian
  have hKsq : K*K = K := geo_ker_sq hQ.isHermitian
  have hZsq : Z*Z = Z := by simp [Z, mul_sub, sub_mul, hKsq]
  have hKP : K*P = 0 := by
    rw [← geo_root_sq hP, ← mul_assoc, (geo_support_iff hP hQ.isHermitian).mp h, zero_mul]
  have hPK : P*K = 0 := by
    simpa only [conjTranspose_mul, hK.isHermitian.eq, hP.isHermitian.eq, conjTranspose_zero]
      using congrArg Matrix.conjTranspose hKP
  have hQK : Q*K = 0 := geo_mul_ker hQ.isHermitian
  have hKQ : K*Q = 0 := by
    simpa only [conjTranspose_mul, hK.isHermitian.eq, hQ.isHermitian.eq, conjTranspose_zero]
      using congrArg Matrix.conjTranspose hQK
  have hQB : (Q+K).PosDef := by
    change (Q + cfc (fun x : ℝ => if x = 0 then 1 else 0) Q).PosDef
    nth_rw 1 [← cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint]
    rw [← cfc_add Q (fun x : ℝ => x) _ continuousOn_id
      (geo_cfc_cont hQ.isHermitian _)]
    apply geo_cfc_pd _ hQ.isHermitian
    intro i
    split_ifs with hi
    · simp [hi]
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hQ.eigenvalues_nonneg i) (Ne.symm hi)) le_rfl
  have hsp := (CFC.exists_pos_algebraMap_le_iff hQB.isHermitian.isSelfAdjoint).mpr
    (fun _ hx => hQB.isStrictlyPositive.spectrum_pos hx)
  obtain ⟨d,hd,hdQ⟩ := hsp
  have hBd := sandwich_mono Z hdQ
  rw [hZ.eq, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, hZsq] at hBd
  have hZQ : Z * (Q + K) * Z = Q := by simp [Z, mul_add, sub_mul, mul_sub, hKsq, hQK, hKQ]
  rw [hZQ] at hBd
  let b : ℝ := ‖P‖ + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hPnorm : P ≤ b • (1 : Op A) := by
    refine hP.isHermitian.isSelfAdjoint.le_algebraMap_norm_self.trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right (by dsimp [b]; linarith) (by positivity)
  have hPb := sandwich_mono Z hPnorm
  rw [hZ.eq, Matrix.mul_smul, mul_one, Matrix.smul_mul, hZsq,
    show Z*P*Z = P by simp [Z, sub_mul, mul_sub, hKP, hPK]] at hPb
  refine ⟨b/d, div_pos hb hd, hPb.trans ?_⟩
  have hs := smul_le_smul_of_nonneg_left hBd (div_nonneg hb.le hd.le)
  rwa [smul_smul, div_mul_cancel₀ b hd.ne'] at hs

end ChoiOrder

section UniformEstimate
variable {I : Type} [Fintype I]

private lemma regularized_half_bounds {A B : Op I} (hA : IsDensityMatrix A)
    (hB : B.PosSemidef) {c e : ℝ} (hc : 0 < c) (hAB : A ≤ c • B) (he : 0 < e) :
    geoMoment A (geoAug A (geoInvShift B e)) (1/2) ≤ c + 1 ∧
    geoMoment A (geoAug A (geoInvShift B e)) (-1/2) ≤ (B.trace.re + e * Fintype.card I + 1) / 2 := by
  let T := B + (e : ℂ) • 1
  let S := supportPower T (-1/2)
  let X := S * A * S
  have hT : T.PosDef := by
    rw [show T = cfc (fun x : ℝ => x+e) B from (geo_shift_cfc hB.isHermitian e).symm]
    exact geo_cfc_pd _ hB.isHermitian _ fun i => add_pos_of_nonneg_of_pos (hB.eigenvalues_nonneg i) he
  have ⟨hS, _, hSTS⟩ := geo_shift_sq hB he
  change S.IsHermitian at hS
  change S * T * S = 1 at hSTS
  have hX : X.PosSemidef := by simpa only [X, hS.eq] using hA.1.conjTranspose_mul_mul_same S
  have hBT : B ≤ T := le_add_of_nonneg_right (by
    have h : 0 ≤ e • (1 : Op I) := (Matrix.PosSemidef.one.smul he.le).nonneg
    exact h)
  have hXle : X ≤ c • (1 : Op I) := by
    have hu := sandwich_mono S (hAB.trans (smul_le_smul_of_nonneg_left hBT hc.le))
    simpa only [X, hS.eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hSTS] using hu
  have hXu : ∀ i, hX.isHermitian.eigenvalues i ≤ c := by
    intro i
    have h : X ≤ algebraMap ℝ (Op I) c := by rwa [Algebra.algebraMap_eq_smul_one]
    exact (le_algebraMap_iff_spectrum_le hX.isHermitian.isSelfAdjoint).mp h _ (hX.isHermitian.eigenvalues_mem_spectrum_real i)
  have hTX : (T * X).trace.re = 1 := by
    unfold X
    rw [← mul_assoc T (S*A) S, Matrix.trace_mul_cycle, ← mul_assoc (S*T) S A, hSTS, one_mul, hA.2, Complex.one_re]
  have hbound_pos : supportPower X (1 + 1/2) ≤ (c + 1) • X := by
    nth_rw 2 [← cfc_id' ℝ X hX.isHermitian.isSelfAdjoint]
    rw [supportPower, ← cfc_const_mul _ (fun x : ℝ => x) X continuousOn_id]
    refine (cfc_le_iff _ _ X (geo_cfc_cont hX.isHermitian _) (geo_cfc_cont hX.isHermitian _)
      hX.isHermitian.isSelfAdjoint).mpr ?_
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i,rfl⟩
    let x := hX.isHermitian.eigenvalues i
    change (if x = 0 then 0 else x^(1+1/2 : ℝ)) ≤ (c+1)*x
    have hx : 0 ≤ x := hX.eigenvalues_nonneg i
    split_ifs with hz
    · simp [hz]
    · have hxpos := lt_of_le_of_ne hx (Ne.symm hz)
      rw [Real.rpow_add hxpos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm (c+1) x]
      apply mul_le_mul_of_nonneg_left _ hx
      have hsq := Real.sq_sqrt hx
      nlinarith [hXu i, sq_nonneg (Real.sqrt x - 1)]
  have hbound_neg : supportPower X (1 + (-1/2)) ≤ (1/2 : ℝ) • (X + 1) := by
    have hg : (1/2 : ℝ) • (X+1) = cfc (fun x : ℝ => (1/2)*(x+1)) X := by
      rw [cfc_const_mul _ _ X (geo_cfc_cont hX.isHermitian _),
        cfc_add_const _ (fun x : ℝ => x) X continuousOn_id hX.isHermitian.isSelfAdjoint,
        cfc_id' ℝ X hX.isHermitian.isSelfAdjoint, map_one]
    rw [supportPower, hg]
    refine (cfc_le_iff _ _ X (geo_cfc_cont hX.isHermitian _) (geo_cfc_cont hX.isHermitian _)
      hX.isHermitian.isSelfAdjoint).mpr ?_
    rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i,rfl⟩
    let x := hX.isHermitian.eigenvalues i
    change (if x = 0 then 0 else x^(1+(-1/2) : ℝ)) ≤ (1/2)*(x+1)
    split_ifs with hz
    · norm_num [hz]
    · rw [show (1+(-1/2) : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
      nlinarith [Real.sq_sqrt (hX.eigenvalues_nonneg i), sq_nonneg (Real.sqrt x-1)]
  have hPos := traceProd_mono hT.posSemidef hbound_pos
  have hNeg := traceProd_mono hT.posSemidef hbound_neg
  rw [Algebra.mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, hTX, mul_one] at hPos
  rw [Algebra.mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_add,
    Matrix.mul_one, Matrix.trace_add, Complex.add_re, hTX] at hNeg
  have ht : T.trace.re = B.trace.re + e * Fintype.card I := by
    simp [T, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Complex.mul_re]
  rw [ht] at hNeg
  constructor
  · exact (geo_trace_regular hA.1 hB he (1/2)).symm.le.trans hPos
  · refine (geo_trace_regular hA.1 hB he (-1/2)).symm.le.trans ?_
    exact hNeg.trans_eq (by ring)

set_option maxHeartbeats 600000 in
private lemma state_nu_uniform [Nonempty I] {A B : Op I} (hA : IsDensityMatrix A)
    (hB : B.PosSemidef) {c T : ℝ} (hc : 0 < c) (hAB : A ≤ c • B) (hT : B.trace.re ≤ T) :
    ∃ ν : ℝ, geometricNu A B = (ν : EReal) ∧ ν ≤ c + 1 + (T + 2) / 2 + 1 := by
  let C := geoAug A (geoInvSupported B 0)
  let m := geoMoment A C
  have hSupp := support_of_le_smul hA.1 hAB
  have hCB : C.PosDef := geo_aug_pd hA.1 (geo_invSupported_pd hB le_rfl)
  have hlim (r : ℝ) : Tendsto (fun e => geoMoment A (geoAug A (geoInvShift B e)) r)
      (𝓝[>] (0 : ℝ)) (𝓝 (m r)) := by
    have hP : ∀ᶠ e in 𝓝[>] (0 : ℝ), (geoAug A (geoInvShift B e)).PosDef := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
      exact geo_aug_pd hA.1 (geo_invShift_pd hB he)
    have hL := geo_cfc_lim (geo_aug_lim hA.1 hB.isHermitian hSupp) hCB hP r
    exact geo_trace_cont.continuousAt.tendsto.comp (tendsto_const_nhds.mul hL)
  have hmpos : m (1/2) ≤ c+1 := by
    apply le_of_tendsto (hlim _)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
    exact (regularized_half_bounds hA hB hc hAB he).1
  have hmneg : m (-1/2) ≤ (T+2)/2 := by
    apply le_of_tendsto (hlim _)
    have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, e < (Fintype.card I : ℝ)⁻¹ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (inv_pos.mpr hcard))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with e he hsmall
    have hlt : e * Fintype.card I ≤ 1 := (le_div_iff₀ hcard).mp (by simpa [one_div] using hsmall.le)
    exact (regularized_half_bounds hA hB hc hAB he).2.trans (by linarith)
  refine ⟨m (1/2) + m (-1/2) + 1, ?_, by linarith⟩
  have ha : geometricD (3/2) A B = ((Real.logb 2 (m (1/2)) / (1/2) : ℝ) : EReal) := by
    rw [show (3/2 : ℝ) = 1+(1/2) by norm_num, geoD_support hA hB hSupp]
  have hb : geometricD (1/2) A B = ((Real.logb 2 (m (-1/2)) / (-1/2) : ℝ) : EReal) := by
    conv_lhs => rw [show (1/2 : ℝ) = 1+(-1/2) by norm_num]
    exact geoD_support hA hB hSupp _
  have hm (r : ℝ) : 0 < m r := geo_moment_pos hCB hA r
  have hexp (r : ℝ) : exp2Ext (r : EReal) = ((2 : ℝ)^r : ℝ) := by simp [exp2Ext]
  rw [geometricNu, ha, hb, ← EReal.coe_mul, ← EReal.coe_mul, hexp, hexp,
    show (1/2 : ℝ)*(Real.logb 2 (m (1/2))/(1/2)) = Real.logb 2 (m (1/2)) by ring,
    show (-1/2 : ℝ)*(Real.logb 2 (m (-1/2))/(-1/2)) = Real.logb 2 (m (-1/2)) by ring,
    Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num) (hm _),
    Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num) (hm _)]
  simp only [← EReal.coe_one, ← EReal.coe_add]

end UniformEstimate

section InfiniteLimit
variable {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
private lemma geo_logb_mono {A B : Op I} (hA : A.PosDef) (hB : B.PosDef) (h : A ≤ B) :
    cfc (Real.logb 2) A ≤ cfc (Real.logb 2) B := by
  have hp : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hl := smul_le_smul_of_nonneg_left (CFC.log_le_log h hA.isStrictlyPositive) hp
  rw [show Real.logb 2 = (fun x => (Real.log 2)⁻¹ * Real.log x) by
    funext x; simp [Real.logb, div_eq_inv_mul]]
  simpa only [CFC.log, ← cfc_const_mul _ _ A (geo_cfc_cont hA.isHermitian _),
    ← cfc_const_mul _ _ B (geo_cfc_cont hB.isHermitian _)] using hl

private lemma geo_missing_regularized {A B : Op I}
    (hA : IsDensityMatrix A) (hB : B.PosSemidef) (hmiss : ¬ SupportIncluded A B) :
    Tendsto (fun e : ℝ => (A * cfc (Real.logb 2) (geoAug A (geoInvShift B e))).trace.re)
      (𝓝[>] (0 : ℝ)) atTop := by
  let R := geoRoot A
  let K := geoKerProj B
  let L := R * K * R
  let C (e : ℝ) := geoAug A (geoInvShift B e)
  have hR : Rᴴ = R := (geo_root_psd hA.1).isHermitian.eq
  have hK : K.PosSemidef := geo_ker_psd hB.isHermitian
  have hL : L.PosSemidef := by simpa only [L, hR] using hK.conjTranspose_mul_mul_same R
  have hLne : L ≠ 0 := by
    have heq : (K*R)ᴴ * (K*R) = L := by
      rw [conjTranspose_mul, hR, hK.isHermitian.eq]
      change (R*K)*(K*R) = R*K*R
      rw [← mul_assoc (R*K), mul_assoc R K K, geo_ker_sq hB.isHermitian]
    intro hzero
    exact hmiss ((geo_support_iff hA.1 hB.isHermitian).mpr
      (Matrix.conjTranspose_mul_self_eq_zero.mp (heq.trans hzero)))
  have hLA : L ≤ A := by
    have h := sandwich_mono R (geo_ker_le_one hB.isHermitian)
    rw [hR, mul_one, geo_root_sq hA.1] at h
    exact h
  have htrace : 0 < (A * L).trace.re := by
    have hLL : (L * L).PosSemidef := by
      simpa only [hL.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self L
    have hLLne : L * L ≠ 0 := by
      intro hz
      exact hLne (Matrix.conjTranspose_mul_self_eq_zero.mp (by rwa [hL.isHermitian.eq]))
    exact ((Complex.pos_iff.mp (lt_of_le_of_ne hLL.trace_nonneg
      (Ne.symm (hLL.trace_eq_zero_iff.not.mpr hLLne)))).1).trans_le (by
        exact (traceProd_mono hL hLA).trans_eq (congrArg Complex.re (Matrix.trace_mul_comm L A)))
  let hC (e : ℝ) (he : 0 < e) : (C e).PosDef := geo_aug_pd hA.1 (geo_invShift_pd hB he)
  obtain ⟨b,hb,hbC⟩ := (CFC.exists_pos_algebraMap_le_iff (hC 1 zero_lt_one).isHermitian.isSelfAdjoint).mpr
    (fun _ hx => (hC 1 zero_lt_one).isStrictlyPositive.spectrum_pos hx)
  have hbC' : b • (1 : Op I) ≤ C 1 := by rwa [Algebra.algebraMap_eq_smul_one] at hbC
  have hComp {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
      cfc (fun x : ℝ => (b + e⁻¹*x)/2) L ≤ C e := by
    have hInv : geoInvShift B 1 ≤ geoInvShift B e := by
      refine (cfc_le_iff _ _ B (geo_cfc_cont hB.isHermitian _) (geo_cfc_cont hB.isHermitian _)
        hB.isHermitian.isSelfAdjoint).mpr ?_
      rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i,rfl⟩
      exact (inv_le_inv₀ (by linarith [hB.eigenvalues_nonneg i])
        (by linarith [hB.eigenvalues_nonneg i])).mpr (by linarith)
    have hmono := sandwich_mono R hInv
    rw [hR] at hmono
    have hconst : b • (1 : Op I) ≤ C e := hbC'.trans (add_le_add_left hmono _)
    have hi : e⁻¹ • K ≤ geoInvShift B e := by
      unfold K geoKerProj geoInvShift
      rw [← cfc_const_mul _ _ B (geo_cfc_cont hB.isHermitian _)]
      apply (cfc_le_iff _ _ B (geo_cfc_cont hB.isHermitian _) (geo_cfc_cont hB.isHermitian _)
        hB.isHermitian.isSelfAdjoint).mpr
      rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      split_ifs with hi
      · simp [hi]
      · simpa using (inv_nonneg.mpr (add_nonneg (hB.eigenvalues_nonneg i) he.le))
    have hker := sandwich_mono R hi
    rw [hR, Matrix.mul_smul, Matrix.smul_mul] at hker
    have hkernel : e⁻¹ • L ≤ C e :=
      hker.trans (le_add_of_nonneg_right (geo_ker_psd hA.1.isHermitian).nonneg)
    have hadd := smul_le_smul_of_nonneg_left (add_le_add hconst hkernel) (show 0 ≤ (1/2 : ℝ) by norm_num)
    have hCsum : (1/2 : ℝ) • (C e + C e) = C e := by rw [← two_smul ℝ, smul_smul]; norm_num
    rw [hCsum] at hadd
    have hformula : cfc (fun x : ℝ => (b + e⁻¹*x)/2) L =
        (1/2 : ℝ) • (b • (1 : Op I) + e⁻¹ • L) := by
      rw [show (fun x : ℝ => (b + e⁻¹*x)/2) = fun x => (1/2)*(b+e⁻¹*x) by
          funext x; ring,
        cfc_const_mul _ _ L (geo_cfc_cont hL.isHermitian _),
        cfc_const_add _ _ L (geo_cfc_cont hL.isHermitian _) hL.isHermitian.isSelfAdjoint,
        cfc_const_mul_id _ _ hL.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    exact hformula.le.trans hadd
  let x := hL.isHermitian.eigenvalues
  let w := geoWeight hL.isHermitian A
  have hw := geo_weight_nonneg hL.isHermitian hA.1
  have hx := hL.eigenvalues_nonneg
  have hsum : 0 < ∑ i, w i * x i := by
    rw [← geo_trace_cfc hL.isHermitian A (fun x : ℝ => x), cfc_id' ℝ L hL.isHermitian.isSelfAdjoint]
    exact htrace
  obtain ⟨i,hi⟩ : ∃ i, 0 < w i * x i := by
    by_contra! h
    exact (not_lt_of_ge (Finset.sum_nonpos (fun j _ => h j))) hsum
  have ⟨hwi,hxi⟩ := (mul_pos_iff.mp hi).resolve_right (fun h => (not_lt_of_ge (hw i)) h.1)
  let f (e : ℝ) := w i * (Real.logb 2 ((b + e⁻¹ * x i)/2) - Real.logb 2 (b/2)) + Real.logb 2 (b/2)
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) atTop := by
    have hInv := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).atTop_mul_const hxi
    have hlin : Tendsto (fun e : ℝ => (b+e⁻¹*x i)/2) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using ((tendsto_atTop_add_const_left _ b hInv).atTop_mul_const (show 0 < (2 : ℝ)⁻¹ by norm_num))
    have hlog := (Real.tendsto_logb_atTop (show 1 < (2 : ℝ) by norm_num)).comp hlin
    have hs := tendsto_atTop_add_const_right _ (-Real.logb 2 (b/2)) hlog
    simpa only [sub_eq_add_neg, Function.comp_apply, f] using
      (tendsto_atTop_add_const_right _ (Real.logb 2 (b/2)) (Tendsto.const_mul_atTop hwi hs))
  refine tendsto_atTop_mono' _ ?_ hlim
  have hnhds : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hnhds] with e he he1
  let g (t : ℝ) := (b+e⁻¹*t)/2
  have hg : (cfc g L).PosDef := geo_cfc_pd _ hL.isHermitian _ fun j => by
    exact div_pos (add_pos_of_pos_of_nonneg hb (mul_nonneg (inv_nonneg.mpr he.le) (hx j))) (by norm_num)
  have hle := traceProd_mono hA.1 (geo_logb_mono hg (hC e he) (hComp he he1.le))
  have hformula : (A * cfc (Real.logb 2) (cfc g L)).trace.re = ∑ j, w j * Real.logb 2 (g (x j)) := by
    rw [← cfc_comp' (Real.logb 2) g L _ (geo_cfc_cont hL.isHermitian _) hL.isHermitian.isSelfAdjoint,
      geo_trace_cfc hL.isHermitian]
    rw [hL.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ((finite_range _).image _).continuousOn _
  rw [hformula] at hle
  apply le_trans _ hle
  have hsum' : ∑ j, w j = 1 := geo_weights_sum hL.isHermitian hA
  have hconst : ∑ j, w j * Real.logb 2 (b/2) = Real.logb 2 (b/2) := by rw [← Finset.sum_mul, hsum', one_mul]
  have hsum_le := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => w j * (Real.logb 2 (g (x j)) - Real.logb 2 (b/2)))
    (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num)
      (by positivity : 0 < b/2) (by dsimp [g]; gcongr; exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr he.le) (hx j))))))
    (Finset.mem_univ i)
  simp only [mul_sub, Finset.sum_sub_distrib, hconst] at hsum_le
  dsimp [f, g] at hsum_le ⊢
  rw [mul_sub]
  linarith

private lemma geo_missing_tendsto {A B : Op I} (hA : IsDensityMatrix A) (hB : B.PosSemidef)
    (hmiss : ¬ SupportIncluded A B) :
    Tendsto (fun a : ℝ => geometricD a A B) orderOne (𝓝 (⊤ : EReal)) := by
  refine tendsto_order.mpr ⟨fun v hv => ?_, fun _ hv => (not_lt_of_ge le_top hv).elim⟩
  obtain ⟨e,he,hv'⟩ : ∃ e : ℝ, 0 < e ∧ v <
      ((A * cfc (Real.logb 2) (geoAug A (geoInvShift B e))).trace.re : EReal) := by
    have h := tendsto_order.mp (EReal.tendsto_coe_atTop.comp (geo_missing_regularized hA hB hmiss))
    have hEv := (h.1 v hv).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    obtain ⟨e, hv', he⟩ := hEv.exists
    exact ⟨e,he,hv'⟩
  have hpd := geo_aug_pd hA.1 (geo_invShift_pd hB he)
  have hlim := (EReal.tendsto_coe.mpr (geo_moment_slope hA hpd)).comp orderOne_sub
  have hEv := (tendsto_order.mp hlim).1 v hv'
  have hnear : ∀ᶠ a : ℝ in orderOne, -1 ≤ a-1 ∧ a-1 ≤ 1 := by
    have h := (tendsto_order.mp (orderOne_sub.mono_right nhdsWithin_le_nhds)).1 (-1) (by norm_num)
    have h' := (tendsto_order.mp (orderOne_sub.mono_right nhdsWithin_le_nhds)).2 1 (by norm_num)
    exact (h.and h').mono fun _ ha => ⟨ha.1.le,ha.2.le⟩
  filter_upwards [hEv, hnear, self_mem_nhdsWithin (s := {x : ℝ | 0 < x ∧ x ≠ 1}) (a := 1)] with a ha hn has
  have hreg := geo_regularized_bound hA hB he hn.1 hn.2 (sub_ne_zero.mpr has.2)
  rw [show 1+(a-1) = a by ring] at hreg
  refine lt_of_lt_of_le ?_ hreg
  exact ha

private lemma geo_state_limit {A B : Op I} (hA : IsDensityMatrix A) (hB : B.PosSemidef) :
    Tendsto (fun a : ℝ => geometricD a A B) orderOne (𝓝 (bsD A B)) := by
  by_cases hs : SupportIncluded A B
  · exact geo_supported_tendsto hA hB hs
  · have hb : bsD A B = ⊤ := by simp only [bsD, if_neg hs]
    rw [hb]
    exact geo_missing_tendsto hA hB hs

end InfiniteLimit

section ChannelLimit
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Nonempty I] [Nonempty J] in
private lemma cp_smul {M : Superop I J} (hM : CP M) (c : ℝ) (X : Op I) : M (c • X) = c • M X := by
  obtain ⟨m,K,hK⟩ := hM
  simp only [hK, kraus_smul]

private lemma support_submatrix_smul_iff {K L : Type} [Fintype K] [Fintype L]
    (P Q : Op L) (g : K ≃ L) {c : ℝ} (hc : c ≠ 0) :
    SupportIncluded (c • P.submatrix g g) (c • Q.submatrix g g) ↔ SupportIncluded P Q := by
  have hEq (D : Op L) (v : K → ℂ) :
      (c • D.submatrix g g) *ᵥ v = 0 ↔ D *ᵥ (v ∘ g.symm) = 0 := by
    rw [Matrix.smul_mulVec, Matrix.submatrix_mulVec_equiv, smul_eq_zero, or_iff_right hc]
    constructor
    · intro h
      funext j
      obtain ⟨i,rfl⟩ := g.surjective j
      exact congrFun h i
    · intro h
      rw [h]
      rfl
  simp only [SupportIncluded, SetLike.le_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h v hv
    have hcomp : (v ∘ g) ∘ g.symm = v := by
      funext i
      exact congrArg v (g.apply_symm_apply i)
    have hq : Q *ᵥ ((v ∘ g) ∘ g.symm) = 0 := by rwa [hcomp]
    have hp := (hEq P (v ∘ g)).mp (h ((hEq Q (v ∘ g)).mpr hq))
    rwa [hcomp] at hp
  · intro h v hv
    exact (hEq P v).mpr (h ((hEq Q v).mp hv))

omit [Nonempty J] in
private lemma choi_test_state {N M : Superop I J} (hN : CP N) (hM : CP M)
    (h : ¬ SupportIncluded (choi N) (choi M)) :
    ∃ (r : ℕ) (X : Op (Fin r × I)), IsDensityMatrix X ∧
      ¬ SupportIncluded (idTensorSuperop N X) (idTensorSuperop M X) := by
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let v : Fin d × I → ℂ := fun p => if e p.1 = p.2 then 1 else 0
  let c : ℝ := (d : ℝ)⁻¹
  let X : Op (Fin d × I) := c • vecMulVec v (star v)
  have hd : 0 < (d : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := inv_pos.mpr hd
  have hX : IsDensityMatrix X := by
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star v).smul hc.le, ?_⟩
    have htrace : (vecMulVec v (star v)).trace = (d : ℂ) := by
      rw [Matrix.trace_vecMulVec, dotProduct, Fintype.sum_prod_type]
      simp [v]
    rw [show X.trace = c • (vecMulVec v (star v)).trace by exact Matrix.trace_smul _ _, htrace]
    rw [Complex.real_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    simp [c, hd.ne']
  let g : Fin d × J ≃ I × J := e.prodCongr (Equiv.refl J)
  have hMap (F : Superop I J) (hF : CP F) :
      idTensorSuperop F X = c • (choi F).submatrix g g := by
    ext p q
    have hBlock : (Matrix.of (fun i i' => X (p.1, i) (q.1, i'))) =
        c • Matrix.single (e p.1) (e q.1) (1 : ℂ) := by
      ext i i'
      simp only [Matrix.of_apply, X, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, v,
        Complex.real_smul, Matrix.single]
      split_ifs <;> simp_all [eq_comm]
    change (F (Matrix.of (fun i i' => X (p.1, i) (q.1, i')))) p.2 q.2 = _
    rw [hBlock, cp_smul hF]
    rfl
  refine ⟨d,X,hX,?_⟩
  rw [hMap N hN, hMap M hM]
  exact fun hsub => h ((support_submatrix_smul_iff (choi N) (choi M) g hc.ne').mp hsub)

omit [Nonempty I] [Fintype J] in
private lemma output_nonempty {r : ℕ} (X : Op (Fin r × I)) (hX : IsDensityMatrix X) :
    Nonempty (Fin r × J) := by
  by_cases hr : r = 0
  · subst r
    have ht := hX.2
    simp [Matrix.trace] at ht
  · exact ⟨⟨⟨0, Nat.pos_of_ne_zero hr⟩, Classical.choice inferInstance⟩⟩

omit [Nonempty I] [Nonempty J] in
private lemma state_le_channel (D : Divergence) (N M : Superop I J) {r : ℕ}
    (X : {X : Op (Fin r × I) // IsDensityMatrix X}) :
    D (idTensorSuperop N X.1) (idTensorSuperop M X.1) ≤ channelD D N M := by
  unfold channelD
  exact le_iSup_of_le r (le_iSup (fun Y : {X : Op (Fin r × I) // IsDensityMatrix X} =>
    D (idTensorSuperop N Y.1) (idTensorSuperop M Y.1)) X)

set_option maxHeartbeats 600000 in
private lemma channel_lower_limit {N M : Superop I J} (hN : IsChannel N) (hM : CP M)
    {v : EReal} (hv : v < channelD bsD N M) :
    ∀ᶠ a : ℝ in orderOne, v < channelD (geometricD a) N M := by
  obtain ⟨r,hr⟩ := lt_iSup_iff.mp hv
  obtain ⟨X,hX⟩ := lt_iSup_iff.mp hr
  let _ : Nonempty (Fin r × J) := output_nonempty (J := J) X.1 X.2
  have hp := tensor_density hN X.2
  have hq := tensor_cp_pos hM X.2.1
  let P := idTensorSuperop N X.1
  let Q := idTensorSuperop M X.1
  let d : DecidableEq (Fin r × J) := inferInstance
  have ht : Tendsto (fun a => @geometricD a (Fin r × J) _ d P Q) orderOne
      (𝓝 (@bsD (Fin r × J) _ d P Q)) := by
    rw [Subsingleton.elim d (Classical.decEq (Fin r × J))]
    exact geo_state_limit hp hq
  have hev : ∀ᶠ a in orderOne, v < @geometricD a (Fin r × J) _ d P Q :=
    (tendsto_order.mp ht).1 _ hX
  filter_upwards [hev] with a ha
  exact ha.trans_le (state_le_channel (geometricD a) N M X)

set_option maxHeartbeats 600000 in
private lemma state_uniform_upper {N M : Superop I J} (hN : IsChannel N) (hM : CP M)
    {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T)
    (hDom : ∀ {r : ℕ} (X : Op (Fin r × I)), X.PosSemidef →
      idTensorSuperop N X ≤ c • idTensorSuperop M X)
    (hTr : ∀ {r : ℕ} (X : Op (Fin r × I)), IsDensityMatrix X → (idTensorSuperop M X).trace.re ≤ T) :
    ∃ (k ε : ℝ), 0 ≤ k ∧ 0 < ε ∧ ∀ a : ℝ, a ≠ 1 → a < 1 + ε →
      ∀ r : ℕ, ∀ X : {X : Op (Fin r × I) // IsDensityMatrix X},
        geometricD a (idTensorSuperop N X.1) (idTensorSuperop M X.1) ≤
          bsD (idTensorSuperop N X.1) (idTensorSuperop M X.1) + ((k * |a-1| : ℝ) : EReal) := by
  let U := c + 1 + (T + 2) / 2 + 1
  have hU : 1 < U := by dsimp [U]; linarith
  let ε := Real.log 3 / (4 * Real.log U)
  have hε : 0 < ε := div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) (Real.log_pos hU))
  let k := 4 * (Real.logb 2 U)^2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨k,ε,hk,hε,?_⟩
  intro a ha hεa r X
  let _ : Nonempty (Fin r × J) := output_nonempty (J := J) X.1 X.2
  let P := idTensorSuperop N X.1
  let Q := idTensorSuperop M X.1
  have hp : IsDensityMatrix P := tensor_density hN X.2
  have hq : Q.PosSemidef := tensor_cp_pos hM X.2.1
  have hDom' : P ≤ c • Q := hDom X.1 X.2.1
  have hs := support_of_le_smul hp.1 hDom'
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · let d : DecidableEq (Fin r × J) := inferInstance
    have hl : @geometricD a (Fin r × J) _ d P Q ≤ @bsD (Fin r × J) _ d P Q := by
      rw [Subsingleton.elim d (Classical.decEq (Fin r × J))]
      exact geo_supported_left hp hq hs hlt
    have hnon : (0 : EReal) ≤ ((k * |a-1| : ℝ) : EReal) := by
      exact_mod_cast mul_nonneg hk (abs_nonneg _)
    exact hl.trans (by simpa only [add_zero] using add_le_add_right hnon (@bsD (Fin r × J) _ d P Q))
  · obtain ⟨ν,hν,hνU⟩ := state_nu_uniform hp hq hc hDom' (hTr X.1 X.2)
    have hState := geometric_state_continuity P Q hp hq
    have hν3 : 3 ≤ ν := by
      have hv := hState.1
      rw [hν] at hv
      change (((3 : ℕ) : ℝ) : EReal) ≤ (ν : EReal) at hv
      exact EReal.coe_le_coe_iff.mp hv
    have hνpos := Real.log_pos (show 1 < ν by linarith)
    have hlog := Real.log_le_log (show 0 < ν by linarith) hνU
    have hδ : 0 < a-1 := sub_pos.mpr hgt
    have hδdom : GeometricDelta P Q (a-1) := by
      refine ⟨by simp [hν],by simp [hν],hδ,?_⟩
      rw [hν, EReal.toReal_coe]
      have hsmall : a-1 < ε := by linarith
      exact hsmall.trans_le (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num))
        (by positivity) (by gcongr))
    have hb := hState.2 (a-1) hδdom
    rw [show 1+(a-1) = a by ring, hν, EReal.toReal_coe] at hb
    have herror : 4 * (a-1) * (Real.logb 2 ν)^2 ≤ k * |a-1| := by
      rw [abs_of_pos hδ]
      have hνlog := Real.logb_le_logb_of_le (show 1 < (2 : ℝ) by norm_num) (by linarith : 0 < ν) hνU
      have hνlog0 := Real.logb_nonneg (show 1 < (2 : ℝ) by norm_num) (show 1 ≤ ν by linarith)
      have hsquare : (Real.logb 2 ν)^2 ≤ (Real.logb 2 U)^2 := by gcongr
      dsimp [k]
      nlinarith [mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 4*(a-1) by positivity)]
    let d : DecidableEq (Fin r × J) := inferInstance
    change @geometricD a (Fin r × J) _ d P Q ≤
      @bsD (Fin r × J) _ d P Q + ((k * |a-1| : ℝ) : EReal)
    rw [Subsingleton.elim d (Classical.decEq (Fin r × J))]
    have herr := add_le_add_right (EReal.coe_le_coe_iff.mpr herror)
      (@bsD (Fin r × J) _ (Classical.decEq (Fin r × J)) P Q)
    exact hb.trans herr

end ChannelLimit

set_option maxHeartbeats 600000 in
theorem solution {I : Type} [Fintype I] [Nonempty I]
    {J : Type} [Fintype J] [Nonempty J] (N M : Superop I J) (hN : IsChannel N) (hM : CP M) :
    Tendsto (fun a : ℝ => channelD (geometricD a) N M) orderOne (𝓝 (channelD bsD N M)) := by
  have hCPN : CP N := by
    obtain ⟨m,K,_,hK⟩ := hN
    exact ⟨m,K,hK⟩
  apply tendsto_order.mpr
  refine ⟨fun _ hv => channel_lower_limit hN hM hv, fun v hv => ?_⟩
  have hS : SupportIncluded (choi N) (choi M) := by
    by_contra hm
    obtain ⟨r,X,hX,hmX⟩ := choi_test_state hCPN hM hm
    have ht : (⊤ : EReal) ≤ channelD bsD N M := by
      have hval : bsD (idTensorSuperop N X) (idTensorSuperop M X) = ⊤ := by simp [bsD,hmX]
      rw [← hval]
      exact state_le_channel bsD N M ⟨X,hX⟩
    exact (not_lt_of_ge (le_top.trans ht)) hv
  obtain ⟨c,hc,hcDom⟩ := support_bound (choi_cp_psd hCPN) (choi_cp_psd hM) hS
  obtain ⟨T,hT,hTr⟩ := tensor_trace_bounded hM
  obtain ⟨k,ε,hk,hε,hest⟩ := state_uniform_upper hN hM hc hT
    (fun _ hX => lift_choi_le hCPN hM hcDom hX) (fun _ hX => hTr _ hX)
  obtain ⟨b,hb₁,hb₂⟩ : ∃ b : ℝ, channelD bsD N M < (b : EReal) ∧ (b : EReal) < v := by
    obtain ⟨w,hw₁,hw₂⟩ := exists_between hv
    have hwtop : w ≠ ⊤ := ne_top_of_lt hw₂
    have hwbot : w ≠ ⊥ := ne_bot_of_gt hw₁
    exact ⟨w.toReal, by rwa [EReal.coe_toReal hwtop hwbot], by rwa [EReal.coe_toReal hwtop hwbot]⟩
  have hcont : Continuous (fun a : ℝ => ((b + k * |a-1| : ℝ) : EReal)) := by
    exact continuous_coe_real_ereal.comp (by fun_prop)
  have hlim : Tendsto (fun a : ℝ => ((b + k*|a-1| : ℝ) : EReal)) orderOne (𝓝 (b : EReal)) := by
    simpa using (hcont.continuousAt (x := 1)).tendsto.mono_left (show orderOne ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hEv := (tendsto_order.mp hlim).2 v hb₂
  have hnear : ∀ᶠ a : ℝ in orderOne, a < 1+ε := by
    exact mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [hEv,hnear,self_mem_nhdsWithin (s := {x : ℝ | 0 < x ∧ x ≠ 1}) (a := 1)] with a ha hsmall hpunct
  apply lt_of_le_of_lt _ ha
  apply iSup_le
  intro r
  apply iSup_le
  intro X
  refine (hest a hpunct.2 hsmall r X).trans ?_
  rw [EReal.coe_add]
  exact add_le_add_left ((state_le_channel bsD N M X).trans hb₁.le) _
