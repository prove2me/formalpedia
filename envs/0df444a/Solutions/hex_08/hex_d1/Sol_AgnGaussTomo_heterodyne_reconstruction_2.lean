-- Prove2me | solution 2 for AgnGaussTomo.heterodyne_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:31:09.883898+00:00
-- url     : https://prove2.me/submissions/7fe7fb99-1b43-4f90-8e32-aab837a5a6ae

import Mathlib
import Definitions.hex_4a.hex_70.Def_AgnGaussTomo_energy
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Theorems.hex_6d.hex_cd.Thm_AgnGaussTomo_heterodyne_covariance_inflation
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_ff.hex_3c.Thm_BosonicResources_gaussian_covariance_uncertainty
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Theorems.hex_93.hex_a5.Thm_BosonicLearn_gaussianState_classical_family
import Theorems.hex_47.hex_d9.Thm_BosonicLearn_loewner_inv_form_le
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Theorems.hex_61.hex_72.Thm_AgnGaussTomo_gaussian_ordered_perturbation

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open BosonicLearn GaussEITomo

namespace AgnGaussTomo
namespace HeterodyneReconstruction
noncomputable section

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

omit [DecidableEq ι] in
private lemma squared_frob_mulVec (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    (vnorm2 (M *ᵥ x)) ^ 2 ≤ (Mᵀ * M).trace * (vnorm2 x) ^ 2 := by
  simp only [vnorm2, Real.sq_sqrt (by positivity : 0 ≤ ∑ i, (M *ᵥ x) i ^ 2),
    Real.sq_sqrt (by positivity : 0 ≤ ∑ i, x i ^ 2)]
  have e : (Mᵀ * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
    change (∑ i, ∑ j, M j i * M j i) = _
    rw [Finset.sum_comm]; simp only [sq]
  rw [e, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) x

private lemma whitened_mean_sq (V C : Matrix ι ι ℝ) (hV : V.PosDef) (hC : C.PosDef)
    (y : ι → ℝ) :
    vnorm2 ((invSqrt V) *ᵥ y) ^ 2 ≤
      (V⁻¹ * C).trace * vnorm2 ((invSqrt C) *ᵥ y) ^ 2 := by
  let R := CFC.sqrt C
  let T := invSqrt V
  have hR : Rᵀ = R := (CFC.sqrt_nonneg C).posSemidef.isHermitian.eq
  have hT : Tᵀ = T := (CFC.sqrt_nonneg V).posSemidef.inv.isHermitian.eq
  have rr : R * R = C := CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg
  have tt : T * T = V⁻¹ := by
    change (CFC.sqrt V)⁻¹ * (CFC.sqrt V)⁻¹ = V⁻¹
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg]
  have hu : IsUnit R := by
    apply (isUnit_pow_iff (show 2 ≠ 0 by decide)).mp
    rw [sq, rr]
    exact hC.isUnit
  have hy : (T * R) *ᵥ ((invSqrt C) *ᵥ y) = T *ᵥ y := by
    rw [mulVec_mulVec, Matrix.mul_assoc, show R * invSqrt C = 1 from
      Matrix.mul_nonsing_inv _ (R.isUnit_iff_isUnit_det.mp hu), mul_one]
  have ht : ((T * R)ᵀ * (T * R)).trace = (V⁻¹ * C).trace := by
    rw [transpose_mul, hT, hR, Matrix.mul_assoc, ← Matrix.mul_assoc T T R, tt,
      ← Matrix.mul_assoc, trace_mul_cycle, rr, trace_mul_comm]
  simpa only [hy, ht] using squared_frob_mulVec (T * R) (invSqrt C *ᵥ y)

private def ungroupIdx {n : ℕ} (i : InterleavedQuadrature (Fin n)) : Fin n ⊕ Fin n :=
  if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1

private theorem group_ungroup {n : ℕ} (i : InterleavedQuadrature (Fin n)) :
    groupIdx (ungroupIdx i) = i := by
  rcases i with ⟨i,k⟩
  fin_cases k <;> rfl

private theorem gaussian_physical {n : ℕ} (V : OscillatorCovariance (Fin n))
    (hV : ∃ (τ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ),
      GaussianAt τ.coefficients m V) :
    V.PosDef ∧ (grouped V).PosDef ∧
    (grouped V)⁻¹ ≤ (J (Fin n) ℝ)ᵀ * grouped V * J (Fin n) ℝ := by
  obtain ⟨τ,m,hτ⟩ := hV
  let X := grouped V
  let Y := (1 / 2 : ℝ) • X
  let μ := fun i => m (groupIdx i)
  have hg : BosonicLearn.IsGaussianState τ μ Y := by
    change GaussianAt τ.coefficients (fun i => μ (ungroupIdx i))
      (fun i j => 2 * Y (ungroupIdx i) (ungroupIdx j))
    simpa only [μ, Y, X, grouped, Matrix.smul_apply, smul_eq_mul, group_ungroup,
      ← mul_assoc, show (2:ℝ) * (1/2) = 1 from by norm_num, one_mul] using hτ
  have hY := (BosonicResources.gaussian_overlap τ τ μ μ Y Y hg hg).1
  have hXY : (2 : ℝ) • Y = X := by simp [Y, smul_smul]
  have hX : X.PosDef := hXY ▸ hY.smul (show (0:ℝ)<2 by norm_num)
  have hVp : V.PosDef := by
    have h := hX.submatrix (Function.LeftInverse.injective (fun i => group_ungroup i))
    convert h using 1
    ext i j; change V i j = V (groupIdx (ungroupIdx i)) (groupIdx (ungroupIdx j))
    rw [group_ungroup,group_ungroup]
  refine ⟨hVp, hX, ?_⟩
  let K := J (Fin n) ℝ
  have homega : (fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0) = -K := by
    dsimp [K,J]; rw [fromBlocks_neg]; simp
  have hi : Y⁻¹ = (2 : ℝ) • X⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp [Y, smul_smul,
      Matrix.nonsing_inv_mul X (X.isUnit_iff_isUnit_det.mp hX.isUnit)]
  have hunc := BosonicResources.gaussian_covariance_uncertainty τ μ Y hg
  change (Y - (1/4:ℝ) • ((fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0)ᵀ *
    Y⁻¹ * (fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0))).PosSemidef at hunc
  rw [homega, hi] at hunc
  have hraw : (X - Kᵀ * X⁻¹ * K).PosSemidef := by
    convert (hunc.smul (show 0 ≤ (2:ℝ) by norm_num)) using 1
    simp only [smul_sub, hXY, transpose_neg, neg_mul, mul_neg,
      mul_smul_comm, smul_mul_assoc, smul_smul]
    norm_num
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hk : K*K = -1 := J_squared (Fin n) ℝ
  have hkt : Kᵀ*Kᵀ = -1 := by rw [show Kᵀ = -K from J_transpose _ _, neg_mul_neg,hk]
  apply le_iff.mpr
  change (Kᵀ * X * K - X⁻¹).PosSemidef
  convert hraw.conjTranspose_mul_mul_same K using 1
  rw [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul]
  congr 1
  calc X⁻¹ = (Kᵀ * Kᵀ) * X⁻¹ * (K * K) := by rw [hk,hkt]; simp
       _ = _ := by noncomm_ring
private def groupEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ InterleavedQuadrature (Fin n) where
  toFun := groupIdx
  invFun := ungroupIdx
  left_inv := by rintro (i|i) <;> rfl
  right_inv := group_ungroup



private theorem group_gaussian_iff {n : ℕ} (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n)) :
    IsGaussianState ρ (m ∘ groupIdx) ((1/2:ℝ) • grouped V) ↔ GaussianAt ρ.coefficients m V := by
  change GaussianAt _ (fun i => m (groupIdx (ungroupIdx i)))
    (fun i j => 2 * ((1/2:ℝ) * V (groupIdx (ungroupIdx i)) (groupIdx (ungroupIdx j)))) ↔ _
  simp only [group_ungroup, ← mul_assoc, show (2:ℝ)*(1/2)=1 by norm_num, one_mul]

private theorem group_trace {n : ℕ} (V : OscillatorCovariance (Fin n)) :
    (grouped V).trace = V.trace :=
  (groupEquiv n).sum_comp (fun i => V i i)

omit [DecidableEq ι] in
private theorem trace_mono {A B : Matrix ι ι ℝ} (h : A ≤ B) : A.trace ≤ B.trace := by
  have H := (le_iff.mp h).trace_nonneg
  rwa [trace_sub,sub_nonneg] at H

private theorem inverse_trace_sum (V : Matrix ι ι ℝ) (hV : V.PosDef) :
    2*(Fintype.card ι:ℝ) ≤ V.trace + V⁻¹.trace := by
  have h := (hV.inv.posSemidef.conjTranspose_mul_mul_same (V-1)).trace_nonneg
  have hu := V.isUnit_iff_isUnit_det.mp hV.isUnit
  have e : (V-1)ᴴ * V⁻¹ * (V-1) = V + V⁻¹ - (1+1) := by
    rw [conjTranspose_sub,hV.isHermitian.eq,conjTranspose_one,sub_mul,one_mul,
      Matrix.mul_nonsing_inv _ hu,mul_sub,sub_mul,Matrix.nonsing_inv_mul _ hu,one_mul,mul_one]
    abel
  rw [e,trace_sub,trace_add,trace_add,trace_one] at h
  linarith

private theorem gaussian_energy {n : ℕ} (ρ : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) :
    V.PosDef ∧ (n:ℝ) + V⁻¹.trace ≤ 6 * energy m V := by
  obtain ⟨hv,_,hg⟩ := gaussian_physical V ⟨ρ,m,hρ⟩
  let J := Matrix.J (Fin n) ℝ
  have hj : J*Jᵀ = 1 := by dsimp [J]; rw [J_transpose,mul_neg,J_squared,neg_neg]
  have ht := trace_mono hg
  have eq : (grouped V)⁻¹ = grouped V⁻¹ := Matrix.inv_submatrix_equiv V (groupEquiv n) (groupEquiv n)
  change ((grouped V)⁻¹).trace ≤ (Jᵀ*grouped V*J).trace at ht
  rw [eq, group_trace, trace_mul_cycle, hj, one_mul, group_trace] at ht
  have hs := inverse_trace_sum V hv
  simp only [InterleavedQuadrature, Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hs
  refine ⟨hv,?_⟩
  unfold energy
  have hm : 0 ≤ ∑ a, m a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  linarith

private theorem state_of_larger {n : ℕ} (π : State (Occupation (Fin n)))
    (m μ : InterleavedQuadrature (Fin n) → ℝ) (V W : OscillatorCovariance (Fin n))
    (hπ : GaussianAt π.coefficients m V) (hw : (W-V).PosSemidef) :
    ∃ σ : State (Occupation (Fin n)), GaussianAt σ.coefficients μ W := by
  have h := (hw.submatrix groupIdx).smul (show (0:ℝ) ≤ 1/2 by norm_num)
  change ((1/2:ℝ) • (grouped W-grouped V)).PosSemidef at h
  rw [smul_sub] at h
  obtain ⟨σ,hh⟩ := gaussianState_exists_of_le _ _ _ ((group_gaussian_iff π m V).mpr hπ)
    (μ ∘ groupIdx) ((1/2:ℝ) • grouped W) h
  exact ⟨σ,(group_gaussian_iff σ μ W).mp hh⟩

private theorem gaussian_fallback (n : ℕ) : ∃ σ : State (Occupation (Fin n)),
    σ ∈ OptGaussTomo.boseGauss n := by
  obtain ⟨f,_,h,_⟩ := gaussianState_classical_family n
  obtain ⟨m,V,hf⟩ := h (0,0)
  exact ⟨f (0,0), _, _, hf⟩

/-- The deterministic error propagation in Appendix A.2.1.  The covariance inflation
makes the covariance difference positive, so the trace norm in (S72) becomes a trace. -/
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

private lemma gaussian_perturbation_interleaved {n : ℕ} (ρ σ : State (Occupation (Fin n)))
    (m p : InterleavedQuadrature (Fin n) → ℝ) (V W : OscillatorCovariance (Fin n))
    (hρ : GaussianAt ρ.coefficients m V) (hσ : GaussianAt σ.coefficients p W) (hl : V ≤ W) :
    traceDist ρ.coefficients σ.coefficients ≤ ENNReal.ofReal (2*(V⁻¹*(W-V)).trace) +
      ENNReal.ofReal (vnorm2 (invSqrt V *ᵥ (p-m))) := by
  let e := groupEquiv n
  let X := grouped V
  let Y := grouped W
  let d := p-m
  obtain ⟨hv,hX,_⟩ := gaussian_physical V ⟨ρ,m,hρ⟩
  have hs : ((1/2:ℝ) • Y - (1/2:ℝ) • X).PosSemidef := by
    rw [← smul_sub]; exact ((le_iff.mp hl).submatrix groupIdx).smul (by norm_num)
  have h := AgnGaussTomo.gaussian_ordered_perturbation ρ σ (m ∘ groupIdx) (p ∘ groupIdx)
    ((1/2:ℝ) • X) ((1/2:ℝ) • Y) ((group_gaussian_iff ρ m V).2 hρ) ((group_gaussian_iff σ p W).2 hσ) hs
  have hXinv : ((1/2:ℝ) • X)⁻¹ = (2:ℝ) • X⁻¹ := by
    let _ : Invertible (1/2:ℝ) := invertibleOfNonzero (by norm_num)
    rw [Matrix.inv_smul _ _ (X.isUnit_iff_isUnit_det.mp hX.isUnit),invOf_eq_inv]; norm_num
  have hXr : X⁻¹ = (V⁻¹).submatrix e e := Matrix.inv_submatrix_equiv V e e
  have hD : Y-X = (W-V).submatrix e e := rfl
  have eq1 : (((1/2:ℝ) • X)⁻¹*((1/2:ℝ) • Y-(1/2:ℝ) • X)).trace=(V⁻¹*(W-V)).trace := by
    rw [hXinv,← smul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,
      one_smul,hXr,hD,submatrix_mul_equiv]; exact e.sum_comp (fun i => (V⁻¹*(W-V)) i i)
  have deq : p ∘ groupIdx - m ∘ groupIdx = d ∘ e := rfl
  have qe : (d ∘ e) ⬝ᵥ (X⁻¹ *ᵥ (d ∘ e))=d ⬝ᵥ (V⁻¹ *ᵥ d) := by
    rw [hXr,Matrix.submatrix_mulVec_equiv]; simp [Function.comp_assoc,comp_equiv_dotProduct_comp_equiv]
  let R := invSqrt V
  have rt : Rᵀ=R := (CFC.sqrt_nonneg V).posSemidef.inv.isHermitian.eq
  have rr : R*R=V⁻¹ := by change (CFC.sqrt V)⁻¹*(CFC.sqrt V)⁻¹=V⁻¹; rw [← Matrix.mul_inv_rev,CFC.sqrt_mul_sqrt_self V hv.posSemidef.nonneg]
  have sq : (R *ᵥ d) ⬝ᵥ (R *ᵥ d)=d ⬝ᵥ (V⁻¹ *ᵥ d) := by
    rw [← Matrix.dotProduct_transpose_mulVec,rt,Matrix.mulVec_mulVec,rr,dotProduct_comm]
  have nrm : Real.sqrt (d ⬝ᵥ (V⁻¹ *ᵥ d))=vnorm2 (R *ᵥ d) := by
    rw [← sq]; simp [vnorm2,dotProduct,pow_two]
  rw [eq1,hXinv,deq,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,qe,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),nrm] at h
  rw [traceDist_comm']
  simpa only [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'] using h

private theorem reconstruction_error {n : ℕ} (hn : 1 ≤ n) (ζ : ℝ) (hz : 0 ≤ ζ) (hs : ζ ≤ 1/4)
    (ρ π σ : State (Occupation (Fin n))) (m μ : InterleavedQuadrature (Fin n) → ℝ)
    (V W : OscillatorCovariance (Fin n))
    (hπ : GaussianAt π.coefficients m V) (hσ : GaussianAt σ.coefficients μ W)
    (hρ : traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal ζ)
    (hl : V ≤ W) (hu : W-V ≤ (2*ζ/(1-ζ)) • (V+1))
    (hm : vnorm2 (invSqrt ((1/2:ℝ) • (V+1)) *ᵥ (μ-m)) ≤ ζ) :
    traceDist ρ.coefficients σ.coefficients ≤ ENNReal.ofReal (100*((n:ℝ)+V⁻¹.trace)*ζ) ∧
      traceDist ρ.coefficients σ.coefficients ≤ ENNReal.ofReal (100*energy m V*ζ) := by
  obtain ⟨hv,hE⟩ := gaussian_energy π m V hπ
  have hW := (gaussian_energy σ μ W hσ).1
  let T := (n:ℝ) + V⁻¹.trace
  let C := (1/2:ℝ) • (V+1)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi : 0 ≤ V⁻¹.trace := hv.inv.posSemidef.trace_nonneg
  have hT : 1 ≤ T := by dsimp [T]; linarith
  have hzT : ζ ≤ T*ζ := by simpa using mul_le_mul_of_nonneg_right hT hz
  have hc : C.PosDef := (hv.add PosDef.one).smul (show (0:ℝ)<1/2 by norm_num)
  have cardI : ((1:OscillatorCovariance (Fin n))).trace = 2*(n:ℝ) := by
    rw [trace_one]; simp [InterleavedQuadrature,mul_comm]
  have htr : (V⁻¹*C).trace ≤ T := by
    dsimp only [C,T]
    rw [Matrix.mul_smul, mul_add, Matrix.nonsing_inv_mul V (V.isUnit_iff_isUnit_det.mp hv.isUnit),
      mul_one, trace_smul, trace_add, cardI, smul_eq_mul]
    linarith
  have htr0 : 0 ≤ (V⁻¹*C).trace := trace_product_nonneg hv.inv.posSemidef hc.posSemidef
  have hmean : vnorm2 (invSqrt V *ᵥ (μ-m)) ≤ T*ζ := by
    have hm0 : 0 ≤ vnorm2 (invSqrt C *ᵥ (μ-m)) := Real.sqrt_nonneg _
    have h1 := whitened_mean_sq V C hv hc (μ-m)
    have h2 := mul_le_mul htr ((sq_le_sq₀ hm0 hz).mpr hm) (sq_nonneg _) (by linarith : 0≤T)
    have h3 := mul_le_mul_of_nonneg_right (show T ≤ T^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (show 0 ≤ T by linarith)]) (sq_nonneg ζ)
    apply (sq_le_sq₀ (show 0 ≤ vnorm2 _ from Real.sqrt_nonneg _) (mul_nonneg (by linarith) hz)).mp
    rw [mul_pow]; exact h1.trans (h2.trans h3)
  let k := 2*ζ/(1-ζ)
  have hk : 0 ≤ k := div_nonneg (by positivity) (by linarith)
  have hks : k ≤ 3*ζ := by
    apply (div_le_iff₀ (by linarith : 0 < 1-ζ)).mpr
    nlinarith only [mul_nonneg hz (sub_nonneg.mpr hs),hz]
  have ht2 : ((1:OscillatorCovariance (Fin n))+V⁻¹).trace ≤ 2*T := by
    rw [trace_add,cardI]; dsimp [T]; linarith
  have ht0 : 0 ≤ ((1:OscillatorCovariance (Fin n))+V⁻¹).trace :=
    (PosSemidef.one.add hv.inv.posSemidef).trace_nonneg
  have h2 := trace_pair_mono hu hv.inv.posSemidef
  rw [trace_mul_comm (W-V) V⁻¹,trace_mul_comm (k • _) V⁻¹,Matrix.mul_smul,mul_add,
    Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp hv.isUnit),mul_one,trace_smul,smul_eq_mul] at h2
  have hcov : 2*(V⁻¹*(W-V)).trace ≤ 12*(T*ζ) := by
    have h3 := mul_le_mul hks ht2 ht0 (by positivity : 0 ≤ 3*ζ)
    linarith only [h2,h3,show (3*ζ)*(2*T)=6*(T*ζ) by ring]
  have c0 : 0 ≤ T*ζ := mul_nonneg (by linarith) hz
  have hπσ : traceDist π.coefficients σ.coefficients ≤ ENNReal.ofReal (14*(T*ζ)) := by
    refine (gaussian_perturbation_interleaved π σ m μ V W hπ hσ hl).trans ?_
    have h1 := add_le_add (ENNReal.ofReal_le_ofReal hcov) (ENNReal.ofReal_le_ofReal hmean)
    rw [← ENNReal.ofReal_add (by positivity : 0≤12*(T*ζ)) c0] at h1
    exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith only [c0]))
  have dist := (traceDist_triangle ρ.coefficients π.coefficients σ.coefficients).trans
    (add_le_add hρ hπσ)
  rw [← ENNReal.ofReal_add hz (by positivity : 0 ≤ 14*(T*ζ))] at dist
  constructor
  · exact dist.trans (ENNReal.ofReal_le_ofReal (by change _ ≤ 100*T*ζ; nlinarith only [hzT,c0]))
  · have h6 : T*ζ ≤ (6*energy m V)*ζ := mul_le_mul_of_nonneg_right hE hz
    exact dist.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hzT,c0,h6]))

/-- A Gaussian reconstruction map from estimated heterodyne moments. The map takes an
arbitrary classical estimate and is independent of the unknown state and its moments. -/
theorem _root_.solution : ∀ n : ℕ, 1 ≤ n → ∀ ζ : ℝ, 0 ≤ ζ → ζ ≤ 1/4 →
    ∃ decode : (InterleavedQuadrature (Fin n) → ℝ) → OscillatorCovariance (Fin n) →
      State (Occupation (Fin n)),
    (∀ μ U, decode μ U ∈ OptGaussTomo.boseGauss n) ∧
    ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
      (V : OscillatorCovariance (Fin n)) (μ : InterleavedQuadrature (Fin n) → ℝ)
      (U : OscillatorCovariance (Fin n)),
      GaussianAt π.coefficients m V →
      traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal ζ →
      U.transpose = U →
      vnorm2 (invSqrt ((1/2:ℝ) • (V+1)) *ᵥ (μ-m)) ≤ ζ →
      frobNorm (invSqrt ((1/2:ℝ) • (V+1))*U*invSqrt ((1/2:ℝ) • (V+1))-1) ≤ ζ →
      traceDist ρ.coefficients (decode μ U).coefficients ≤
        ENNReal.ofReal (100*((n:ℝ)+V⁻¹.trace)*ζ) ∧
      traceDist ρ.coefficients (decode μ U).coefficients ≤ ENNReal.ofReal (100*energy m V*ζ) := by
  classical
  intro n hn ζ hz hs
  obtain ⟨fallback,hfallback⟩ := gaussian_fallback n
  let W (U : OscillatorCovariance (Fin n)) := (2/(1-ζ)) • U - 1
  let decode (μ : InterleavedQuadrature (Fin n) → ℝ) (U : OscillatorCovariance (Fin n)) :=
    if h : ∃ σ : State (Occupation (Fin n)), GaussianAt σ.coefficients μ (W U) then
      Classical.choose h else fallback
  refine ⟨decode,?_,?_⟩
  · intro μ U
    dsimp only [decode]; split
    · rename_i h; exact ⟨μ,W U,Classical.choose_spec h⟩
    · exact hfallback
  · intro ρ π m V μ U hπ hρ hUt hm hU
    have hV := (gaussian_energy π m V hπ).1
    obtain ⟨hlo,hup⟩ := heterodyne_covariance_inflation V U ζ (by linarith) hUt
      ((hV.add PosDef.one).smul (show (0:ℝ)<1/2 by norm_num)) hU
    have hex := state_of_larger π m μ V (W U) hπ hlo
    have hh : GaussianAt (decode μ U).coefficients μ (W U) := by
      dsimp only [decode]; rw [dif_pos hex]; exact Classical.choose_spec hex
    exact reconstruction_error hn ζ hz hs ρ π _ m μ V _ hπ hh hρ
      (le_iff.mpr hlo) (le_iff.mpr hup) hm

end
end HeterodyneReconstruction
end AgnGaussTomo
