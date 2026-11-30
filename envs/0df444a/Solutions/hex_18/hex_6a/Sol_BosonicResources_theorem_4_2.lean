-- Prove2me | solution 2 for BosonicResources.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T18:37:31.492807+00:00
-- url     : https://prove2.me/submissions/0ff4c1a3-51de-446f-a416-da3aec60cc65

import Mathlib
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
import Theorems.hex_8e.hex_48.Thm_LogLogJam_Supplement_squeezed_fock_realization
import Theorems.hex_b7.hex_25.Thm_LogLogJam_lemma_4_8
import Definitions.hex_71.hex_38.Def_WildeQIT_Schumacher_tensorPow
import Theorems.hex_66.hex_8b.Thm_BosonicLearn_gaussianAt_of_characteristic
import Theorems.hex_9b.hex_a7.Thm_BosonicLearn_isDensity_prod
import Theorems.hex_dc.hex_78.Thm_BosonicLearn_isDensity_reindex
import Theorems.hex_c1.hex_a8.Thm_BosonicLearn_isDensity_of_posSemidef
import Theorems.hex_28.hex_63.Thm_BosonicLearn_gaussianState_exists_of_le
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Theorems.hex_ff.hex_f1.Thm_BosonicResources_lemma_C1
import Definitions.hex_8d.hex_ea.Def_BosonicLearn_successProb
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_fa.hex_31.Thm_LogLogJam_Supplement_nonadaptive_transcript_product
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle
import Theorems.hex_33.hex_75.Thm_StatisticalLearning_iid_packing_kl_converse

namespace HeterodynePhysicalPacking

section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix
namespace GaussianLearningKL

/-- For positive real densities, the log-likelihood ratio is the pointwise difference of logs. -/
private theorem llr_eq_log_densities {X : Type*} [MeasurableSpace X]
    (P Q m : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite m]
    (p q : X → ℝ) (hp : Measurable p) (hq : Measurable q)
    (hpos : ∀ x, 0 < p x) (hqpos : ∀ x, 0 < q x)
    (hP : P = m.withDensity (fun x => ENNReal.ofReal (p x)))
    (hQ : Q = m.withDensity (fun x => ENNReal.ofReal (q x))) :
    P ≪ Q ∧ llr P Q =ᵐ[P] fun x => Real.log (p x) - Real.log (q x) := by
  have hPm : P ≪ m := hP ▸ withDensity_absolutelyContinuous _ _
  have hQm : Q ≪ m := hQ ▸ withDensity_absolutelyContinuous _ _
  have hmQ : m ≪ Q := by
    intro s hs
    rw [hQ, withDensity_apply_eq_zero hq.ennreal_ofReal] at hs
    have hfull : {x | ENNReal.ofReal (q x) ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall (fun x => ENNReal.ofReal_ne_zero_iff.mpr (hqpos x))
    simpa only [hfull, Set.univ_inter] using hs
  have hPQ : P ≪ Q := hPm.trans hmQ
  refine ⟨hPQ, ?_⟩
  have hpr : P.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (p x) := by
    rw [hP]
    exact Measure.rnDeriv_withDensity _ hp.ennreal_ofReal
  have hqr : Q.rnDeriv m =ᵐ[m] fun x => ENNReal.ofReal (q x) := by
    rw [hQ]
    exact Measure.rnDeriv_withDensity _ hq.ennreal_ofReal
  filter_upwards [hPQ (Measure.rnDeriv_eq_div hPm hQm), hPm hpr, hPm hqr] with x hratio hp' hq'
  simp only [llr, hratio, hp', hq', ENNReal.toReal_div, ENNReal.toReal_ofReal (hpos x).le,
    ENNReal.toReal_ofReal (hqpos x).le, Real.log_div (hpos x).ne' (hqpos x).ne']

private def quad {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  WithLp.ofLp x ⬝ᵥ (A *ᵥ WithLp.ofLp x)

private theorem quad_sum {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    quad A x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The expected quadratic form of a centered Gaussian is the trace of the product with
its covariance, and the quadratic form is integrable. -/
theorem quadratic_moment {d : Type} [Fintype d] [DecidableEq d] (A S : Matrix d d ℝ)
    (hS : S.PosSemidef) :
    Integrable (quad A) (multivariateGaussian 0 S) ∧
    ∫ x, quad A x ∂(multivariateGaussian 0 S) = (A * S).trace := by
  let P := multivariateGaussian 0 S
  have hL (i : d) : MemLp (fun x : EuclideanSpace ℝ d => x i) 2 P :=
    by
      change MemLp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := d) i) ∘ id) 2 P
      exact ContinuousLinearMap.comp_memLp' _ IsGaussian.memLp_two_id
  have h0 (i : d) : ∫ x : EuclideanSpace ℝ d, x i ∂P = 0 := by
    have h := (EuclideanSpace.proj i).integral_comp_id_comm (μ := P) IsGaussian.integrable_id
    simpa [P] using h
  have hcov (i j : d) : ∫ x : EuclideanSpace ℝ d, x i * x j ∂P = S j i := by
    have h := covariance_eval_multivariateGaussian (μ := 0) hS i j
    rw [covariance_eq_sub (hL i) (hL j), h0, h0, zero_mul, sub_zero] at h
    exact h.trans (by simpa using hS.isHermitian.apply j i)
  have hprod (i j : d) : Integrable (fun x : EuclideanSpace ℝ d => A i j * (x i * x j)) P :=
    ((hL i).integrable_mul (hL j)).const_mul _
  have he : quad A = fun x => ∑ i, ∑ j, A i j * (x i * x j) := funext (quad_sum A)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j)), ?_⟩
  change (∫ x : EuclideanSpace ℝ d, ∑ i, ∑ j, A i j * (x i * x j) ∂P) = _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprod i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hprod _ j), integral_const_mul, hcov]
  rfl

private noncomputable def normalizer {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) : ℝ :=
  1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card d * S.det)

private noncomputable def pdf {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ)
    (x : EuclideanSpace ℝ d) : ℝ :=
  normalizer S * Real.exp (-(1 / 2) * quad S⁻¹ x)

private theorem normalizer_pos {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) (hS : S.PosDef) :
    0 < normalizer S := by
  unfold normalizer
  have hdet := hS.det_pos
  positivity

private theorem measurable_pdf {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) :
    Measurable (pdf S) := by
  unfold pdf
  simp_rw [quad_sum]
  fun_prop

private theorem density_eq {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) (hS : S.PosDef) :
    multivariateGaussian 0 S = volume.withDensity (fun x => ENNReal.ofReal (pdf S x)) := by
  simpa [pdf, normalizer, quad] using BosonicResources.multivariateGaussian_density 0 S hS

/-- Relative entropy of centered, nondegenerate Gaussians of equal covariance determinant. -/
theorem centered_kl_of_det_eq {d : Type} [Fintype d] [DecidableEq d] (S T : Matrix d d ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (hdet : S.det = T.det) :
    klDiv (multivariateGaussian 0 S) (multivariateGaussian 0 T) =
      ENNReal.ofReal (((T⁻¹ * S).trace - Fintype.card d) / 2) := by
  let P := multivariateGaussian 0 S
  let Q := multivariateGaussian 0 T
  have hsn := normalizer_pos S hS
  have htn := normalizer_pos T hT
  have hnorm : normalizer S = normalizer T := by simp only [normalizer, hdet]
  have hpositive (A : Matrix d d ℝ) (hA : A.PosDef) (x) : 0 < pdf A x :=
    mul_pos (normalizer_pos A hA) (Real.exp_pos _)
  obtain ⟨hac, hr⟩ := llr_eq_log_densities P Q volume _ _
    (measurable_pdf S) (measurable_pdf T) (hpositive S hS) (hpositive T hT)
    (density_eq S hS) (density_eq T hT)
  have hratio : llr P Q =ᵐ[P] fun x => (1/2 : ℝ) * (quad T⁻¹ x - quad S⁻¹ x) := by
    filter_upwards [hr] with x hx
    rw [hx]
    simp only [pdf, Real.log_mul htn.ne' (Real.exp_pos _).ne', hnorm, Real.log_exp]
    ring
  obtain ⟨hiT, heT⟩ := quadratic_moment T⁻¹ S hS.posSemidef
  obtain ⟨hiS, heS⟩ := quadratic_moment S⁻¹ S hS.posSemidef
  have hInt : Integrable (llr P Q) P := (((hiT.sub hiS).const_mul (1/2 : ℝ)).congr hratio.symm)
  change klDiv P Q = _
  rw [klDiv_of_ac_of_integrable hac hInt, integral_congr_ae hratio]
  change ENNReal.ofReal ((∫ x, (1/2 : ℝ) * (quad T⁻¹ x - quad S⁻¹ x) ∂P) + Q.real Set.univ - P.real Set.univ) = _
  rw [integral_const_mul, integral_sub hiT hiS, heT, heS, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.trace_one, probReal_univ, probReal_univ]
  congr 1
  ring

end GaussianLearningKL

end

section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix
namespace GaussianLearningKL

variable {d r : Type} [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]

private def proj (U : Matrix d r ℝ) : Matrix d d ℝ := U * Uᵀ

/-- An isotropic covariance with a relative perturbation on the column space of U. -/
def spike (a t : ℝ) (U : Matrix d r ℝ) : Matrix d d ℝ := a • (1 + t • proj U)

omit [DecidableEq d] in
private theorem proj_sq (U : Matrix d r ℝ) (hU : Uᵀ * U = 1) : proj U * proj U = proj U := by
  dsimp [proj]
  rw [Matrix.mul_assoc U Uᵀ (U * Uᵀ), ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]

omit [DecidableEq d] in
private theorem proj_trace (U : Matrix d r ℝ) (hU : Uᵀ * U = 1) :
    (proj U).trace = Fintype.card r := by
  rw [proj, Matrix.trace_mul_comm, hU, Matrix.trace_one]

omit [DecidableEq d] [DecidableEq r] in
private theorem proj_psd (U : Matrix d r ℝ) : (proj U).PosSemidef := by
  simpa only [proj, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose U

omit [DecidableEq d] [DecidableEq r] in
private theorem trace_cross_nonneg (U V : Matrix d r ℝ) : 0 ≤ (proj V * proj U).trace := by
  have h : (proj V * proj U).trace = ((Vᵀ * U)ᵀ * (Vᵀ * U)).trace := by
    dsimp [proj]
    rw [← Matrix.mul_assoc _ U Uᵀ, Matrix.trace_mul_comm _ Uᵀ, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [h]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self (Vᵀ * U)).trace_nonneg

omit [DecidableEq r] in
theorem spike_posDef {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (U : Matrix d r ℝ) :
    (spike a t U).PosDef :=
  (Matrix.PosDef.one.add_posSemidef ((proj_psd U).smul ht)).smul ha

private theorem spike_det_eq (a t : ℝ) (U V : Matrix d r ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    (spike a t U).det = (spike a t V).det := by
  simp only [spike, Matrix.det_smul]
  congr 1
  unfold proj
  rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hU,
      ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul, hV]

private theorem spike_inv (a t : ℝ) (ha : a ≠ 0) (ht : 1+t ≠ 0)
    (V : Matrix d r ℝ) (hV : Vᵀ * V = 1) :
    (spike a t V)⁻¹ = a⁻¹ • (1 - (t/(1+t)) • proj V) := by
  apply Matrix.inv_eq_left_inv
  dsimp only [spike]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
    sub_mul, one_mul, mul_add, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    proj_sq V hV]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The excess trace of the relative covariance of two equal-rank perturbations. -/
theorem spike_relative_trace (a t : ℝ) (ha : a ≠ 0) (ht : 1+t ≠ 0) (U V : Matrix d r ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ((spike a t V)⁻¹ * spike a t U).trace - Fintype.card d =
      t^2 / (1+t) * ((Fintype.card r : ℝ) - (proj V * proj U).trace) := by
  rw [spike_inv a t ha ht V hV]
  unfold spike
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul,
    sub_mul, one_mul, mul_add, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    proj_trace U hU, proj_trace V hV]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem spike_relative_trace_le (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) (U V : Matrix d r ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ((spike a t V)⁻¹ * spike a t U).trace - Fintype.card d ≤ (Fintype.card r : ℝ) * t^2 := by
  rw [spike_relative_trace a t ha.ne' (by positivity) U V hU hV]
  have hcross := trace_cross_nonneg U V
  calc
    _ ≤ t^2 / (1+t) * (Fintype.card r : ℝ) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hcross) (by positivity)
    _ ≤ t^2 * (Fintype.card r : ℝ) := by
      gcongr
      exact div_le_self (sq_nonneg _) (by linarith)
    _ = _ := mul_comm _ _

private def blocks (A B : Matrix d d ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ := Matrix.fromBlocks A 0 0 B

private theorem blocks_posDef (A B : Matrix d d ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    (blocks A B).PosDef := by
  let _ := hA.isUnit.invertible
  have h : (blocks A B).PosSemidef := by
    have h' := (Matrix.PosDef.fromBlocks₁₁ (0 : Matrix d d ℝ) B hA).mpr (by simpa using hB.posSemidef)
    simpa only [blocks, Matrix.conjTranspose_zero] using h'
  apply h.posDef_iff_det_ne_zero.mpr
  rw [blocks, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hA.det_pos.ne' hB.det_pos.ne'

private theorem blocks_inv (A B : Matrix d d ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    (blocks A B)⁻¹ = blocks A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_left_inv
  simp only [blocks, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.fromBlocks_one]

private theorem blocks_mul (A B C D : Matrix d d ℝ) :
    blocks A B * blocks C D = blocks (A*C) (B*D) := by
  simp [blocks, Matrix.fromBlocks_multiply]

omit [DecidableEq d] in
private theorem blocks_trace (A B : Matrix d d ℝ) : (blocks A B).trace = A.trace + B.trace := by
  simp [blocks, Matrix.trace, Fintype.sum_sum_type]

/-- Gaussian KL bound for two equal-rank spiked covariance blocks, with independent
isotropic scales and independently tunable relative spike sizes on the two blocks. -/
theorem two_block_spikes_kl_le (a b t z : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (U V : Matrix d r ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    klDiv (multivariateGaussian 0 (Matrix.fromBlocks (spike a t U) 0 0 (spike b z U)))
          (multivariateGaussian 0 (Matrix.fromBlocks (spike a t V) 0 0 (spike b z V))) ≤
      ENNReal.ofReal ((Fintype.card r : ℝ) * (t^2 + z^2) / 2) := by
  let S (W : Matrix d r ℝ) := blocks (spike a t W) (spike b z W)
  have hpd (W : Matrix d r ℝ) : (S W).PosDef := blocks_posDef _ _ (spike_posDef ha ht W) (spike_posDef hb hz W)
  have hd : (S U).det = (S V).det := by
    simp only [S, blocks, Matrix.det_fromBlocks_zero₂₁, spike_det_eq a t U V hU hV, spike_det_eq b z U V hU hV]
  change klDiv (multivariateGaussian 0 (S U)) (multivariateGaussian 0 (S V)) ≤ _
  rw [centered_kl_of_det_eq _ _ (hpd U) (hpd V) hd]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [S]
  rw [blocks_inv _ _ (spike_posDef ha ht V) (spike_posDef hb hz V), blocks_mul, blocks_trace]
  simp only [Fintype.card_sum, Nat.cast_add]
  nlinarith only [spike_relative_trace_le a t ha ht U V hU hV,
    spike_relative_trace_le b z hb hz U V hU hV]

/-- Writing the same scaled spike on both diagonal blocks. -/
private theorem passive_block_repr (a t : ℝ) (U : Matrix d r ℝ) :
    a • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) + (a*t) • Matrix.fromBlocks (U * Uᵀ) 0 0 (U * Uᵀ) =
      Matrix.fromBlocks (spike a t U) 0 0 (spike a t U) := by
  rw [← Matrix.fromBlocks_one (l := d) (m := d)]
  simp only [Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_add, add_zero, spike, proj, smul_add, smul_smul]

/-- Gaussian Wigner observations on the finite projector packing used in Theorem S3. -/
theorem passive_packing_kl_le {n : ℕ} (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε)
    (U V : Matrix (Fin n) (Fin ⌈(n : ℝ)/9⌉₊) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    klDiv (multivariateGaussian 0
        ((1/2 : ℝ) • 1 + (90*ε/n) • Matrix.fromBlocks (U*Uᵀ) 0 0 (U*Uᵀ)))
      (multivariateGaussian 0
        ((1/2 : ℝ) • 1 + (90*ε/n) • Matrix.fromBlocks (V*Vᵀ) 0 0 (V*Vᵀ))) ≤
      ENNReal.ofReal (32400*ε^2/n) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  let t : ℝ := 180*ε/n
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hscale : (1/2 : ℝ)*t = 90*ε/n := by dsimp [t]; ring
  rw [← hscale, passive_block_repr, passive_block_repr]
  refine (two_block_spikes_kl_le (1/2) (1/2) t t (by norm_num) (by norm_num) ht ht U V hU hV).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Fintype.card_fin]
  have hr : (⌈(n : ℝ)/9⌉₊ : ℝ) ≤ n := by
    exact_mod_cast (Nat.ceil_le.mpr (by linarith : (n : ℝ)/9 ≤ n))
  calc
    _ ≤ (n : ℝ) * (t^2 + t^2) / 2 := by gcongr
    _ = _ := by dsimp [t]; field_simp; ring

end GaussianLearningKL

end

section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Matrix
namespace GaussianLearningKL

/-- Covariance in Eq. (S107) with squeezing factor λ and relative perturbation t. -/
noncomputable def squeezedCov {d r : Type} [Fintype r] [DecidableEq d] (L t : ℝ) (U : Matrix d r ℝ) :
    Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  (1/2 : ℝ) • Matrix.fromBlocks (L • (1 : Matrix d d ℝ)) 0 0
    (L⁻¹ • ((1 : Matrix d d ℝ) + t • (U*Uᵀ)))

private theorem squeezed_noisy_blocks {d r : Type} [Fintype r] [DecidableEq d]
    (L t : ℝ) (hL : 0 < L) (U : Matrix d r ℝ) :
    squeezedCov L t U + (1/2 : ℝ) • 1 =
      Matrix.fromBlocks (spike ((L+1)/2) 0 U) 0 0
        (spike ((L⁻¹+1)/2) (t/(1+L)) U) := by
  unfold squeezedCov
  rw [← Matrix.fromBlocks_one (l := d) (m := d)]
  simp only [Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_add, add_zero, spike,
    zero_smul, smul_add, smul_smul]
  congr 1
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    change ((1/2 * L⁻¹) * (1 : Matrix d d ℝ) i j +
        (1/2 * (L⁻¹*t)) * (U * Uᵀ) i j) + 1/2 * (1 : Matrix d d ℝ) i j =
      (L⁻¹+1)/2 * (1 : Matrix d d ℝ) i j +
        (((L⁻¹+1)/2) * (t/(1+L))) * (U * Uᵀ) i j
    have hsum : 1+L ≠ 0 := by positivity
    field_simp
    <;> ring

/-- On the squeezed packing, adding vacuum noise reduces the original relative spike by
a factor 1+λ. The unperturbed block contributes zero KL divergence. -/
theorem squeezed_noisy_kl_le {d r : Type} [Fintype d] [Fintype r] [DecidableEq d] [DecidableEq r]
    (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t) (U V : Matrix d r ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    klDiv (multivariateGaussian 0 (squeezedCov L t U + (1/2 : ℝ) • 1))
          (multivariateGaussian 0 (squeezedCov L t V + (1/2 : ℝ) • 1)) ≤
      ENNReal.ofReal ((Fintype.card r : ℝ) * (t/(1+L))^2 / 2) := by
  rw [squeezed_noisy_blocks _ _ hL U, squeezed_noisy_blocks _ _ hL V]
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using
    two_block_spikes_kl_le ((L+1)/2) ((L⁻¹+1)/2) 0 (t/(1+L)) (by positivity) (by positivity)
      le_rfl (by positivity) U V hU hV

/-- The squeezed ensemble of Appendix C.3: λ = 2E, perturbation ζ/n, rank ⌈n/9⌉.
The conclusion is uniform in the physical covariance cap E. -/
theorem squeezed_packing_kl_le {n : ℕ} (hn : 0 < n) (E ζ : ℝ) (hE : 0 < E) (hζ : 0 ≤ ζ)
    (U V : Matrix (Fin n) (Fin ⌈(n : ℝ)/9⌉₊) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    klDiv (multivariateGaussian 0 (squeezedCov (2*E) (ζ/n) U + (1/2 : ℝ) • 1))
          (multivariateGaussian 0 (squeezedCov (2*E) (ζ/n) V + (1/2 : ℝ) • 1)) ≤
      ENNReal.ofReal (ζ^2/(8*E^2*n)) := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  refine (squeezed_noisy_kl_le _ _ (by positivity) (by positivity) U V hU hV).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Fintype.card_fin]
  have hr : (⌈(n : ℝ)/9⌉₊ : ℝ) ≤ n := by
    exact_mod_cast (Nat.ceil_le.mpr (by linarith : (n : ℝ)/9 ≤ n))
  have hfrac : (ζ / n) / (1+2*E) ≤ (ζ / n) / (2*E) := by
    gcongr
    linarith
  calc
    _ ≤ (n : ℝ) * (((ζ/n)/(2*E))^2) / 2 := by gcongr
    _ = _ := by field_simp; ring

end GaussianLearningKL

end

section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open LogLogJam LogLogJam.Supplement BosonicLearn
open scoped Matrix ENNReal
namespace GaussianLearningKL

noncomputable def baseCov (n : ℕ) (a b : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (a • 1) 0 0 (b • 1)

private theorem tanh_half_log (L : ℝ) (hL : 0 < L) :
    Real.tanh (Real.log L/2) = (L-1)/(L+1) := by
  let r := Real.log L/2
  have e2 : Real.exp r * Real.exp r = L := by
    rw [← Real.exp_add, show r+r=Real.log L by dsimp [r]; ring, Real.exp_log hL]
  change Real.tanh r = _
  rw [Real.tanh_eq, Real.exp_neg]
  have hx := Real.exp_pos r
  have hden : 0 < Real.exp r + (Real.exp r)⁻¹ := by positivity
  field_simp
  nlinarith [e2]

private theorem covariance_zero_phase (n : ℕ) (L : ℝ) :
    (1/2 : ℝ) • qpMat (VsqK L 0 n) = baseCov n (L/2) (L⁻¹/2) := by
  have hr : rot 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rot, Matrix.one_apply]
  have hs : Vsq L 0 = !![L, 0; 0, L⁻¹] := by simp [Vsq, hr]
  ext i j
  cases i <;> cases j <;>
    simp [baseCov, qpMat, qpIdx, VsqK, Matrix.kroneckerMap_apply, hs,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    split_ifs <;> ring

/-- A centered one-mode squeezed vacuum with diagonal physical covariance (L/2,1/(2L)). -/
theorem single_mode_squeezed (L : ℝ) (hL : 1 ≤ L) :
    ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ 0 (baseCov 1 (L/2) (L⁻¹/2)) := by
  let r := Real.log L/2
  have hr : 0 ≤ r := by dsimp [r]; exact div_nonneg (Real.log_nonneg hL) (by norm_num)
  obtain ⟨ρ, hρ, _⟩ := squeezed_fock_realization r 0 hr
  refine ⟨ρ, ?_⟩
  have h := hρ.2
  unfold IsGaussQP at h
  have hm : (Matrix.of fun _ _ : Fin 1 => (Real.tanh r : ℂ) * Complex.exp ((2*0 : ℝ)*Complex.I)) =
      ((((L - 1) / (L + 1) : ℝ) * Complex.exp (2 * (0:ℝ) * Complex.I)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [r, tanh_half_log L (by linarith : 0 < L)]
  rw [hm, (lemma_4_8 L 0 hL 1).2, covariance_zero_phase] at h
  simpa only [show (qpVec (0 : Q 1 → ℝ)) = 0 by funext i; cases i <;> rfl] using h

end GaussianLearningKL

end

section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open BosonicLearn
open scoped ENNReal Matrix ComplexOrder
namespace GaussianLearningKL
noncomputable section
private def PP (α : Type) [Fintype α] : Prop :=
  ∀ (f : α → ℕ → ℂ) (s : α → ℂ),
      (∀ i, Summable fun k => ‖f i k‖) → (∀ i, HasSum (f i) (s i)) →
      Summable (fun w : α → ℕ => ‖∏ i, f i (w i)‖) ∧
      HasSum (fun w : α → ℕ => ∏ i, f i (w i)) (∏ i, s i)

private lemma PP_equiv (α β : Type) [Fintype α] [Fintype β] (e : α ≃ β) (ih : PP α) : PP β := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (e i)) (fun i => s (e i)) (fun i => hn (e i))
    (fun i => hs (e i))
  let E : (β → ℕ) ≃ (α → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  have hE : ∀ w : β → ℕ, ∏ i, f (e i) (E w i) = ∏ j, f j (w j) := by
    intro w
    exact Equiv.prod_comp e (fun j => f j (w j))
  have hsE : ∏ i, s (e i) = ∏ j, s j := Equiv.prod_comp e s
  refine ⟨?_, ?_⟩
  · have := (Equiv.summable_iff E).mpr h1
    have hfun : ((fun w : α → ℕ => ‖∏ i, f (e i) (w i)‖) ∘ E) =
        fun w : β → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      show ‖∏ i, f (e i) (E w i)‖ = _
      rw [hE]
    rw [hfun] at this
    exact this
  · have := (Equiv.hasSum_iff E).mpr h2
    have hfun : ((fun w : α → ℕ => ∏ i, f (e i) (w i)) ∘ E) =
        fun w : β → ℕ => ∏ j, f j (w j) := by
      funext w
      show ∏ i, f (e i) (E w i) = _
      rw [hE]
    rw [hfun, hsE] at this
    exact this

private lemma PP_empty : PP PEmpty := by
  intro f s _ _
  have h := hasSum_unique (fun w : PEmpty → ℕ => ∏ i, f i (w i))
  have hn := hasSum_unique (fun w : PEmpty → ℕ => ‖∏ i, f i (w i)‖)
  refine ⟨hn.summable, ?_⟩
  convert h using 1
  simp

private lemma PP_option (α : Type) [Fintype α] (ih : PP α) : PP (Option α) := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (some i)) (fun i => s (some i)) (fun i => hn (some i))
    (fun i => hs (some i))
  let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd (β := fun _ => ℕ)
  have hmulN : Summable fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖ :=
    Summable.mul_norm (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hn none) h1
  have hmulS : Summable fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i) :=
    hmulN.of_norm
  have hmul : HasSum (fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i))
      (s none * ∏ i, s (some i)) :=
    HasSum.mul (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hs none) h2 hmulS
  have hEw : ∀ w : Option α → ℕ, E w = (w none, fun i => w (some i)) := fun w => rfl
  refine ⟨?_, ?_⟩
  · have h3 := (Equiv.summable_iff E).mpr hmulN
    have hfun : ((fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖) ∘ E) =
        fun w : Option α → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun] at h3
    exact h3
  · have h3 := (Equiv.hasSum_iff E).mpr hmul
    have hfun : ((fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i)) ∘ E) =
        fun w : Option α → ℕ => ∏ j, f j (w j) := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun, ← Fintype.prod_option s] at h3
    exact h3

private lemma hasSum_pi_prod (I : Type) [Fintype I] : PP I := by
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => PP α) ?_ ?_ ?_ I
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact PP_equiv α β e ih
  · exact PP_empty
  · intro α _ ih
    exact PP_option α ih

private lemma tensorPow_apply {a : Type} (N : ℕ) (M : Matrix a a ℂ) (x y : Fin N → a) :
    WildeQIT.Schumacher.tensorPow N M x y = ∏ i, M (x i) (y i) := rfl

private lemma isDensity_tensorPow_zero {a : Type} (M : Matrix a a ℂ) :
    IsDensity (WildeQIT.Schumacher.tensorPow 0 M) := by
  have hX : ∀ x y : Fin 0 → a, WildeQIT.Schumacher.tensorPow 0 M x y = 1 := by
    intro x y
    rw [tensorPow_apply]
    simp
  refine isDensity_of_posSemidef _ ?_ ?_ ?_
  · intro s z
    have h : ∑ i ∈ s, ∑ j ∈ s, star (z i) * WildeQIT.Schumacher.tensorPow 0 M i j * z j =
        star (∑ i ∈ s, z i) * ∑ i ∈ s, z i := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hX, mul_one]
    rw [h]
    have h2 : star (∑ i ∈ s, z i) * ∑ i ∈ s, z i = ((Complex.normSq (∑ i ∈ s, z i) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h2]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩
  · exact (hasSum_fintype _).summable
  · rw [tsum_fintype]
    simp [hX]

private lemma isDensity_tensorPow {a : Type} (M : Matrix a a ℂ) (hM : IsDensity M) (N : ℕ) :
    IsDensity (WildeQIT.Schumacher.tensorPow N M) := by
  induction N with
  | zero => exact isDensity_tensorPow_zero M
  | succ N ih =>
    have h := isDensity_reindex (Fin.consEquiv fun _ : Fin (N + 1) => a) (isDensity_prod hM ih)
    have heq : (fun i j : Fin (N + 1) → a =>
        (fun p q : a × (Fin N → a) => M p.1 q.1 * WildeQIT.Schumacher.tensorPow N M p.2 q.2)
          ((Fin.consEquiv fun _ : Fin (N + 1) => a).symm i)
          ((Fin.consEquiv fun _ : Fin (N + 1) => a).symm j)) =
        WildeQIT.Schumacher.tensorPow (N + 1) M := by
      funext x y
      simp [tensorPow_apply, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]
    rw [heq] at h
    exact h


private def copyMatrix (n : ℕ) (ρ : State (Occupation (Fin 1))) : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ :=
  WildeQIT.Schumacher.tensorPow n (fun k l : ℕ => ρ.coefficients (fun _ => k) (fun _ => l))

private theorem copyDensity (n : ℕ) (ρ : State (Occupation (Fin 1))) : IsDensity (copyMatrix n ρ) := by
  apply isDensity_tensorPow
  exact isDensity_reindex (Equiv.funUnique (Fin 1) ℕ) ρ.density

private def tensorState (n : ℕ) (ρ : State (Occupation (Fin 1))) : State (Occupation (Fin n)) :=
  ⟨copyMatrix n ρ, copyDensity n ρ⟩

private def axis {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (i : Fin n) : Fin 1 × Fin 2 → ℝ :=
  fun a => ξ (i, a.2)

private theorem tensor_characteristic {n : ℕ} (ρ : State (Occupation (Fin 1)))
    (hconv : OscillatorCharacteristicSummable ρ.coefficients) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (tensorState n ρ).coefficients ξ =
      ∏ i, oscillatorCharacteristic ρ.coefficients (axis ξ i) := by
  let e := (Equiv.funUnique (Fin 1) ℕ).symm
  let G (i : Fin n) (u v : Occupation (Fin 1)) :=
    ρ.coefficients u v * oscillatorWeylKernel (axis ξ i) v u
  let f (i : Fin n) (u v : ℕ) := G i (e u) (e v)
  have hrow (i : Fin n) (k : ℕ) : Summable (f i k) :=
    e.summable_iff.mpr ((hconv (axis ξ i)).1 (e k))
  have hcol (i : Fin n) : Summable (fun k : ℕ => ∑' l : ℕ, f i k l) := by
    have h := e.summable_iff.mpr ((hconv (axis ξ i)).2)
    have he (k : ℕ) : ∑' l, f i k l = ∑' v, G i (e k) v := e.tsum_eq (G i (e k))
    simpa only [he, G, Function.comp_def] using h
  have hchar (i : Fin n) :
      ∑' k : ℕ, ∑' l : ℕ, f i k l = oscillatorCharacteristic ρ.coefficients (axis ξ i) := by
    have he (k : ℕ) : ∑' l, f i k l = ∑' v, G i (e k) v := e.tsum_eq (G i (e k))
    simp_rw [he]
    exact e.tsum_eq (fun u => ∑' v, G i u v)
  have hterm (u v : Occupation (Fin n)) :
      (tensorState n ρ).coefficients u v * oscillatorWeylKernel ξ v u = ∏ i, f i (u i) (v i) := by
    change (∏ i, ρ.coefficients (fun _ => u i) (fun _ => v i)) * (∏ j, _) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [f, G, e, axis, oscillatorWeylKernel]
    left
    congr 1
  have hrowPi (u : Occupation (Fin n)) :
      ∑' v : Occupation (Fin n), ∏ i, f i (u i) (v i) = ∏ i, ∑' l : ℕ, f i (u i) l :=
    (hasSum_pi_prod (Fin n) _ _ (fun i => (hrow i (u i)).norm) (fun i => (hrow i (u i)).hasSum)).2.tsum_eq
  unfold oscillatorCharacteristic
  simp_rw [hterm, hrowPi]
  have h := (hasSum_pi_prod (Fin n) (fun i k => ∑' l, f i k l) _ (fun i => (hcol i).norm)
     (fun i => (hcol i).hasSum)).2.tsum_eq
  exact h.trans (Finset.prod_congr rfl (fun i _ => hchar i))

def quadrature {n : ℕ} (x : Fin n × Fin 2) : Fin n ⊕ Fin n :=
  if x.2=0 then Sum.inl x.1 else Sum.inr x.1

def gamma (n : ℕ) (a b : ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i j => 2 * baseCov n a b (quadrature i) (quadrature j)

theorem gamma_symm (n : ℕ) (a b : ℝ) : (gamma n a b).transpose = gamma n a b := by
  have h : (baseCov n a b).transpose = baseCov n a b := by
    simp [baseCov, Matrix.fromBlocks_transpose]
  ext i j
  exact congrArg (2 * ·) (congrFun (congrFun h (quadrature i)) (quadrature j))

theorem variance_base {n : ℕ} (a b : ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (gamma n a b) ξ =
      ∑ i, (2*a*ξ (i,0)^2 + 2*b*ξ (i,1)^2) := by
  simp [varianceForm, Fintype.sum_prod_type, Fin.sum_univ_two, gamma, quadrature,
    baseCov, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, ite_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem squeezed_base_exists (n : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∃ ρ : State (Occupation (Fin n)), IsGaussianState ρ 0 (baseCov n (L/2) (L⁻¹/2)) := by
  let a := L/2
  let b := L⁻¹/2
  obtain ⟨ρ,hρ⟩ := single_mode_squeezed L hL
  refine ⟨tensorState n ρ, gaussianAt_of_characteristic _ _ _ (gamma_symm n a b) ?_⟩
  intro ξ
  change oscillatorCharacteristic _ ξ =
    Complex.exp (((-varianceForm (gamma n a b) ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm 0 ξ : ℂ))
  rw [tensor_characteristic ρ hρ.1.2.2.1]
  have he (i : Fin n) : oscillatorCharacteristic ρ.coefficients (axis ξ i) =
      Complex.exp (((-(2*a*ξ (i,0)^2 + 2*b*ξ (i,1)^2)/4 : ℝ) : ℂ)) := by
    have hh := hρ.2 (axis ξ i)
    change _ = Complex.exp (((-varianceForm (gamma 1 a b) (axis ξ i)/4 : ℝ) : ℂ) +
      Complex.I * (meanForm 0 (axis ξ i) : ℂ)) at hh
    simpa [variance_base, axis, meanForm] using hh
  simp_rw [he]
  rw [← Complex.exp_sum]
  congr 1
  simp [variance_base, meanForm]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end GaussianLearningKL

end

section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn
open scoped ENNReal Matrix

namespace GaussianLearningKL

private theorem lower_block_psd {d : Type} [Fintype d] (B : Matrix d d ℝ) (hB : B.PosSemidef) :
    (Matrix.fromBlocks (0 : Matrix d d ℝ) 0 0 B).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨Matrix.IsHermitian.fromBlocks (by simp) (by simp) hB.isHermitian, ?_⟩
  intro x
  simpa [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
    hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr)

private theorem projector_complement_psd {d r : Type} [Fintype d] [Fintype r]
    [DecidableEq d] [DecidableEq r] (U : Matrix d r ℝ) (hU : Uᵀ * U = 1) :
    ((1 : Matrix d d ℝ) - U*Uᵀ).PosSemidef := by
  have hsq : (U*Uᵀ)*(U*Uᵀ) = U*Uᵀ := by
    rw [Matrix.mul_assoc U Uᵀ _, ← Matrix.mul_assoc Uᵀ U _, hU, Matrix.one_mul]
  have h := Matrix.posSemidef_self_mul_conjTranspose (1-U*Uᵀ)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sub_mul, mul_sub, hsq] using h

theorem squeezed_physical {n r : ℕ} (L t : ℝ) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (U : Matrix (Fin n) (Fin r) ℝ) :
    ∃ ρ : State (Occupation (Fin n)), IsGaussianState ρ 0 (squeezedCov L t U) := by
  obtain ⟨ρ,hρ⟩ := squeezed_base_exists n L hL
  apply gaussianState_exists_of_le ρ 0 _ hρ 0
  have hP : (U*Uᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose U
  have h : squeezedCov L t U - baseCov n (L/2) (L⁻¹/2) =
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 ((t/(2*L)) • (U*Uᵀ)) := by
    ext i j
    cases i <;> cases j <;>
      simp [baseCov, squeezedCov, Matrix.smul_apply, smul_eq_mul] <;> ring
  rw [h]
  exact lower_block_psd _ (hP.smul (div_nonneg ht (by linarith : 0 ≤ 2*L)))

theorem squeezed_cap {n r : ℕ} (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t)
    (hcap : 1+t ≤ L^2) (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ*U = 1) :
    ((L/2) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - squeezedCov L t U).PosSemidef := by
  have hI : (((L^2-1-t)/(2*L)) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (div_nonneg (by linarith) (by positivity))
  have hP := (projector_complement_psd U hU).smul (div_nonneg ht (by positivity : 0 ≤ 2*L))
  have h : (L/2) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - squeezedCov L t U =
      Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0
        (((L^2-1-t)/(2*L)) • 1 + (t/(2*L)) • (1-U*Uᵀ)) := by
    rw [← Matrix.fromBlocks_one (l := Fin n) (m := Fin n)]
    ext i j
    cases i <;> cases j <;>
      simp [squeezedCov, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] <;> split_ifs <;> field_simp <;> ring
  rw [h]
  exact lower_block_psd _ (hI.add hP)

end GaussianLearningKL

end

section

open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize IsDensity IsTraceClass
  NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory
open scoped ENNReal Matrix

open BosonicLearn

/-!
# Classical Gaussian mixing of displaced states

Route: write `ρ = matOf A` for a nuclear operator `A = ∑ₖ |lₖ⟩⟨rₖ|`; for `x ∈ ℝ²ⁿ` the displaced
array is `matOf (D_x A D_x⁻¹)` (`cj A x`), a density with characteristic function
`e^{i ξ·x} χ_ρ(ξ)`. Its entries are measurable in `x` (limits of finite sums of continuous
functions) and bounded by `‖A‖`. The mixture `ρ'_{uv} = ∫ (ρ_x)_{uv} dγ(x)` over a probability
measure `γ` is a density by `isDensity_of_posSemidef`, and exchanging `∫ dγ` with the two series
of the Weyl pairing (`fubini_bdd`, with bounds uniform in `x`) gives
`χ_{ρ'}(ξ) = (∫ e^{i ξ·x} dγ) χ_ρ(ξ)`. For `γ = N(m, T)` the integral is the Gaussian
characteristic function (`charFun_multivariateGaussian`).
-/

namespace GaussianLearningKL.Fock
noncomputable section

/-! ### `ℓ²` basics -/

open Classical in
/-- The basis vector `e_i` of `ℓ²(I)`. -/
def bv {I : Type} (i : I) : Hilbert I := lp.single 2 i (1 : ℂ)

lemma bv_apply_self {I : Type} (i : I) : (bv i : Hilbert I) i = 1 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp

lemma bv_apply_ne {I : Type} {i j : I} (h : j ≠ i) : (bv i : Hilbert I) j = 0 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp [h]

lemma inner_bv_left {I : Type} (i : I) (x : Hilbert I) : inner ℂ (bv i) x = x i := by
  classical
  unfold bv
  rw [lp.inner_single_left]
  simp

lemma inner_bv_right {I : Type} (i : I) (x : Hilbert I) :
    inner ℂ x (bv i) = star (x i) := by
  classical
  unfold bv
  rw [lp.inner_single_right]
  simp

lemma norm_bv {I : Type} (i : I) : ‖(bv i : Hilbert I)‖ = 1 := by
  classical
  unfold bv
  rw [lp.norm_single (by norm_num)]
  simp

lemma hasSum_bv {I : Type} (x : Hilbert I) : HasSum (fun i => x i • (bv i : Hilbert I)) x := by
  classical
  have h := lp.hasSum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) x
  refine h.congr_fun fun i => ?_
  unfold bv
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Coordinates of the image of a vector under a bounded operator. -/
lemma clm_apply_hasSum {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I) :
    HasSum (fun w => y w * (A (bv w)) u) ((A y) u) := by
  have h := ((innerSL ℂ (bv u)).comp A).hasSum (hasSum_bv y)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_bv_left, map_smul,
    smul_eq_mul] at h
  exact h

/-- A bounded operator on `ℓ²` is determined by its matrix. -/
lemma clm_ext {I : Type} {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ v u, (A (bv v)) u = (B (bv v)) u) : A = B := by
  ext y u
  refine (clm_apply_hasSum A y u).unique ?_
  refine (clm_apply_hasSum B y u).congr_fun fun w => ?_
  rw [h]

lemma lp_sum_sq_le {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- Cauchy–Schwarz in `ℓ²`, in absolute form. -/
lemma lp_cs {I : Type} (l r : Hilbert I) :
    Summable (fun u => ‖l u‖ * ‖r u‖) ∧ ∑' u, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
  have hb : ∀ s : Finset I, ∑ u ∈ s, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
    intro s
    calc ∑ u ∈ s, ‖l u‖ * ‖r u‖
        ≤ √(∑ u ∈ s, ‖l u‖ ^ 2) * √(∑ u ∈ s, ‖r u‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ √(‖l‖ ^ 2) * √(‖r‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (lp_sum_sq_le l s)) (Real.sqrt_le_sqrt (lp_sum_sq_le r s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖l‖ * ‖r‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs := summable_of_sum_le (fun _ => by positivity) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-! ### Nuclear operators on `ℓ²` -/

/-- The matrix of a bounded operator. -/
def matOf {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ :=
  fun u v => (A (bv v)) u

/-- `A = ∑ₖ |lₖ⟩⟨rₖ|` strongly, with `∑ₖ ‖lₖ‖‖rₖ‖ < ∞`. -/
def IsNuc {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I) : Prop :=
  Summable (fun k => ‖l k‖ * ‖r k‖) ∧ ∀ x, HasSum (fun k => inner ℂ (r k) x • l k) (A x)

/-- The operator `∑ₖ |lₖ⟩⟨rₖ|`. -/
def nucOp {I : Type} (l r : ℕ → Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, (innerSL ℂ (r k)).smulRight (l k)

lemma nucOp_isNuc {I : Type} (l r : ℕ → Hilbert I)
    (h : Summable (fun k => ‖l k‖ * ‖r k‖)) : IsNuc (nucOp l r) l r := by
  refine ⟨h, fun x => ?_⟩
  have hs : Summable (fun k => (innerSL ℂ (r k)).smulRight (l k)) := by
    refine Summable.of_norm ?_
    refine h.congr fun k => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  have h2 := (ContinuousLinearMap.apply ℂ (Hilbert I) x).hasSum hs.hasSum
  simpa [nucOp] using h2

lemma isNuc_entry {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) (u v : I) : HasSum (fun k => l k u * star (r k v)) (matOf A u v) := by
  have h2 := (innerSL ℂ (bv u)).hasSum (h.2 (bv v))
  simp only [innerSL_apply_apply, inner_bv_left, inner_bv_right, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  refine h2.congr_fun fun k => ?_
  ring

/-- The nuclear expansion of the matrix of a nuclear operator. -/
def expOf {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : NuclearExpansion (matOf A) :=
  ⟨l, r, h.1, fun i j => (isNuc_entry h i j).tsum_eq.symm⟩

/-- A nuclear expansion of the matrix of an operator is a nuclear decomposition of the operator. -/
lemma isNuc_of_exp {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (e : NuclearExpansion (matOf A)) : IsNuc A e.left e.right := by
  have h := nucOp_isNuc e.left e.right e.summable
  have hA : nucOp e.left e.right = A := by
    refine clm_ext fun v u => ?_
    have h1 := (isNuc_entry h u v).tsum_eq
    rw [← e.coefficients u v] at h1
    exact h1.symm
  rwa [hA] at h

/-- Every trace-class array is the matrix of a nuclear operator. -/
lemma exists_op {I : Type} (X : Matrix I I ℂ) (hX : IsTraceClass X) :
    ∃ (T : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I), IsNuc T l r ∧ matOf T = X := by
  obtain ⟨e⟩ := hX
  have h := nucOp_isNuc e.left e.right e.summable
  refine ⟨nucOp e.left e.right, e.left, e.right, h, ?_⟩
  funext u v
  rw [e.coefficients u v]
  exact (isNuc_entry h u v).tsum_eq.symm

lemma isNuc_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L (V.symm : Hilbert I →L[ℂ] Hilbert I))
      (fun k => V (l k)) (fun k => V (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := (V : Hilbert I →L[ℂ] Hilbert I).hasSum (h.2 (V.symm x))
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

lemma isNuc_comp {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc (A ∘L (V : Hilbert I →L[ℂ] Hilbert I)) l (fun k => V.symm (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := h.2 (V x)
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- The trace of a nuclear operator. -/
lemma isNuc_trace {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : HasSum (fun u => matOf A u u) (∑' k, inner ℂ (r k) (l k)) := by
  set f : ℕ × I → ℂ := fun p => l p.1 p.2 * star (r p.1 p.2) with hf
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · refine (lp_cs (l k) (r k)).1.congr fun u => ?_
      simp [hf]
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) h.1
      refine le_trans (le_of_eq ?_) (lp_cs (l k) (r k)).2
      refine tsum_congr fun u => ?_
      simp [hf]
  have h1 : ∀ k, HasSum (fun u => f (k, u)) (inner ℂ (r k) (l k)) := by
    intro k
    have h3 := lp.hasSum_inner (𝕜 := ℂ) (r k) (l k)
    refine h3.congr_fun fun u => ?_
    simp [hf]
  have h2 : ∀ u, HasSum (fun k => f (k, u)) (matOf A u u) := fun u => isNuc_entry h u u
  have h4 : HasSum (fun k => inner ℂ (r k) (l k)) (∑' p, f p) := hfs.hasSum.prod_fiberwise h1
  rw [h4.tsum_eq]
  have h5 : HasSum (fun p : I × ℕ => f p.swap) (∑' p, f p) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hfs.hasSum
  exact h5.prod_fiberwise h2

/-! ### Positivity and densities -/

lemma quad_form {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (s : Finset I) (z : I → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j =
      inner ℂ (∑ i ∈ s, z i • (bv i : Hilbert I)) (A (∑ i ∈ s, z i • (bv i : Hilbert I))) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, inner_bv_left]
  unfold matOf
  rw [Complex.star_def]
  ring

/-- Positivity of the quadratic form of an operator. -/
def IsPos {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Prop :=
  ∀ y : Hilbert I, (inner ℂ y (A y)).im = 0 ∧ 0 ≤ (inner ℂ y (A y)).re

lemma isPos_of_matrix {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (h : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).re) : IsPos A := by
  intro y
  have hc : Continuous (fun x : Hilbert I => inner ℂ x (A x)) := by fun_prop
  have ht : Filter.Tendsto (fun s : Finset I => inner ℂ (∑ i ∈ s, y i • (bv i : Hilbert I))
      (A (∑ i ∈ s, y i • (bv i : Hilbert I)))) Filter.atTop (nhds (inner ℂ y (A y))) :=
    (hc.tendsto y).comp (hasSum_bv y)
  have hcl : IsClosed {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  refine hcl.mem_of_tendsto ht (Filter.Eventually.of_forall fun s => ?_)
  rw [← quad_form]
  exact h s (fun i => y i)

lemma matOf_isPos {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} (h : IsPos A)
    (s : Finset I) (z : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).re := by
  rw [quad_form]
  exact h _

lemma isPos_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} (h : IsPos A) :
    IsPos ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L (V.symm : Hilbert I →L[ℂ] Hilbert I)) := by
  intro y
  have h1 : inner ℂ y (((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I)) y) = inner ℂ (V.symm y) (A (V.symm y)) := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
    rfl
  rw [h1]
  exact h _

/-- Unitary conjugation maps densities to densities. -/
lemma density_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (hA : IsNuc A l r)
    (hd : IsDensity (matOf A)) :
    IsDensity (matOf ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I))) := by
  have hA' := isNuc_conj V hA
  refine ⟨⟨expOf hA'⟩, fun s z => matOf_isPos (isPos_conj V (isPos_of_matrix A hd.2.1)) s z, ?_⟩
  have h1 := Complex.hasSum_re (isNuc_trace hA)
  have h2 := Complex.hasSum_re (isNuc_trace hA')
  have h3 : (∑' k, inner ℂ (V (r k)) (V (l k))) = ∑' k, inner ℂ (r k) (l k) := by simp
  have h5 : (∑' k, inner ℂ (r k) (l k)).re = 1 := by
    rw [← hd.2.2.2]
    exact h1.tsum_eq.symm
  rw [h3, h5] at h2
  exact ⟨h2.summable, h2.tsum_eq⟩

/-! ### The multi-mode displacement operators -/

/-- The kernel of the multi-mode displacement `D(z)`. -/
def Kd {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) : ℂ :=
  ∏ j, displacementMatrix (z j) (u j) (w j)

/-- The Weyl phase. -/
def ph {n : ℕ} (a b : Fin n → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

lemma ph_neg_self {n : ℕ} (z : Fin n → ℂ) : ph (-z) z = 1 := by
  unfold ph
  refine Finset.prod_eq_one fun j _ => ?_
  have h : ((-z) j * star (z j) - star ((-z) j) * z j) / 2 = 0 := by
    simp only [Pi.neg_apply, star_neg]
    ring
  rw [h, Complex.exp_zero]

lemma Kd_neg {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) :
    Kd (-z) w u = star (Kd z u w) := by
  unfold Kd
  rw [star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (displacementMatrix_unitary (z j) (w j) (u j)).1

lemma Kd_zero {n : ℕ} (u w : Fin n → ℕ) :
    Kd (0 : Fin n → ℂ) u w = if u = w then 1 else 0 := by
  unfold Kd
  have h : ∀ j, displacementMatrix ((0 : Fin n → ℂ) j) (u j) (w j) =
      if u j = w j then 1 else 0 := fun j => (displacementMatrix_unitary 0 (u j) (w j)).2.1
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_zero]
  simp [funext_iff]

lemma Kd_mul {n : ℕ} (a b : Fin n → ℂ) (u v : Fin n → ℕ) :
    Summable (fun w : Fin n → ℕ => ‖Kd a u w‖ * ‖Kd b w v‖) ∧
    HasSum (fun w : Fin n → ℕ => Kd a u w * Kd b w v) (ph a b * Kd (a + b) u v) := by
  obtain ⟨h1, h2⟩ := displacementMatrix_prod_mul a b u v
  refine ⟨h1, ?_⟩
  unfold ph Kd
  rw [← Finset.prod_mul_distrib]
  exact h2

lemma Kd_col_memℓp {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) :
    Memℓp (fun u : Fin n → ℕ => Kd z u w) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (Kd_mul (-z) z w w).1.congr fun u => ?_
  rw [Kd_neg, norm_star]
  simp [sq]

/-- The `w`-th column of `D(z)`, as a vector of `ℓ²`. -/
def colV {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Hilbert (Fin n → ℕ) :=
  ⟨fun u => Kd z u w, Kd_col_memℓp z w⟩

lemma colV_apply {n : ℕ} (z : Fin n → ℂ) (w u : Fin n → ℕ) : colV z w u = Kd z u w := rfl

lemma colV_inner {n : ℕ} (z : Fin n → ℂ) (w w' : Fin n → ℕ) :
    inner ℂ (colV z w) (colV z w') = if w = w' then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have h := (Kd_mul (-z) z w w').2
  rw [neg_add_cancel, Kd_zero, ph_neg_self, one_mul] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Kd_neg, colV_apply, colV_apply]
  simp [mul_comm]

lemma colV_orthonormal {n : ℕ} (z : Fin n → ℂ) : Orthonormal ℂ (colV z) := by
  classical
  rw [orthonormal_iff_ite]
  intro w w'
  convert colV_inner z w w'

/-- The displacement `D(z)` as an isometry of `ℓ²`. -/
def Dop {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) →ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  (colV_orthonormal z).orthogonalFamily.linearIsometry

lemma Dop_bv {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Dop z (bv w) = colV z w := by
  classical
  unfold Dop bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

lemma Dop_apply {n : ℕ} (z : Fin n → ℂ) (y : Hilbert (Fin n → ℕ)) (u : Fin n → ℕ) :
    HasSum (fun w => y w * Kd z u w) ((Dop z y) u) := by
  have h := clm_apply_hasSum (Dop z).toContinuousLinearMap y u
  simpa [Dop_bv, colV_apply] using h

/-- The Weyl relation for the displacement operators. -/
lemma Dop_mul {n : ℕ} (a b : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop a (Dop b x) = ph a b • Dop (a + b) x := by
  have h : (Dop a).toContinuousLinearMap ∘L (Dop b).toContinuousLinearMap =
      ph a b • (Dop (a + b)).toContinuousLinearMap := by
    refine clm_ext fun v u => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, Dop_bv,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine (Dop_apply a (colV b v) u).unique ?_
    refine (Kd_mul a b u v).2.congr_fun fun w => ?_
    exact mul_comm _ _
  exact DFunLike.congr_fun h x

lemma colV_zero {n : ℕ} (w : Fin n → ℕ) : colV (0 : Fin n → ℂ) w = bv w := by
  ext u
  rw [colV_apply, Kd_zero]
  by_cases h : u = w
  · subst h
    simp [bv_apply_self]
  · simp [h, bv_apply_ne h]

lemma Dop_zero {n : ℕ} (x : Hilbert (Fin n → ℕ)) : Dop (0 : Fin n → ℂ) x = x := by
  have h : (Dop (0 : Fin n → ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Hilbert (Fin n → ℕ)) :=
    clm_ext fun v u => by simp [Dop_bv, colV_zero]
  exact DFunLike.congr_fun h x

lemma Dop_neg_cancel {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop (-z) (Dop z x) = x := by
  rw [Dop_mul, ph_neg_self, one_smul, neg_add_cancel, Dop_zero]

/-- The displacement `D(z)` as a unitary of `ℓ²`, with inverse `D(-z)`. -/
def Deq {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  { toLinearEquiv :=
      { toFun := Dop z
        map_add' := (Dop z).map_add
        map_smul' := (Dop z).map_smul
        invFun := Dop (-z)
        left_inv := Dop_neg_cancel z
        right_inv := fun x => by
          have h := Dop_neg_cancel (-z) x
          rwa [neg_neg] at h }
    norm_map' := (Dop z).norm_map }

lemma Deq_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Deq z x = Dop z x := rfl

lemma Deq_symm_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    (Deq z).symm x = Dop (-z) x := rfl

/-! ### The characteristic function -/

/-- The displacement amplitude of the Weyl operator `W(ξ)`. -/
def zetaOf {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => (-(ξ (j, 1) : ℂ) + Complex.I * (ξ (j, 0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The displacement amplitude shifting the mean by `δ`. -/
def zOf {n : ℕ} (δ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => ((δ (j, 0) : ℂ) + Complex.I * (δ (j, 1) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The characteristic function of a nuclear operator is `∑ₖ ⟨rₖ, W(ξ) lₖ⟩`. -/
lemma char_eq {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf A) ξ = ∑' k, inner ℂ (r k) (Dop (zetaOf ξ) (l k)) := by
  have h1 : ∀ u : Fin n → ℕ, HasSum (fun v => matOf A u v * oscillatorWeylKernel ξ v u)
      (matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u) := by
    intro u
    have h := clm_apply_hasSum A (Dop (zetaOf ξ) (bv u)) u
    have h' : matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u = (A (Dop (zetaOf ξ) (bv u))) u := rfl
    rw [h']
    refine h.congr_fun fun v => ?_
    rw [Dop_bv, colV_apply, mul_comm]
    rfl
  unfold oscillatorCharacteristic
  rw [tsum_congr fun u => (h1 u).tsum_eq, (isNuc_trace (isNuc_comp (Deq (zetaOf ξ)) hA)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, Deq_apply]

lemma phase_alg (a a' c c' s : ℂ) (hs : s * s = 2) :
    (a / s * (c' / s) - a' / s * (c / s)) / 2 +
      (-(c / s) * (a' / s + c' / s) - -(c' / s) * (a / s + c / s)) / 2 = (a * c' - a' * c) / 2 := by
  have h : ∀ x y : ℂ, x / s * (y / s) = x * y / 2 := fun x y => by rw [div_mul_div_comm, hs]
  rw [show -(c / s) * (a' / s + c' / s) = -(c / s * (a' / s)) - c / s * (c' / s) by ring,
    show -(c' / s) * (a / s + c / s) = -(c' / s * (a / s)) - c' / s * (c / s) by ring,
    h, h, h, h, h, h]
  ring

lemma phase_eq {n : ℕ} (δ ξ : Fin n × Fin 2 → ℝ) :
    ph (zetaOf ξ) (zOf δ) * ph (-zOf δ) (zetaOf ξ + zOf δ) =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold ph meanForm
  rw [← Finset.prod_mul_distrib, Fintype.sum_prod_type]
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_add, Fin.sum_univ_two]
  congr 1
  simp only [zetaOf, zOf, Pi.neg_apply, Pi.add_apply, Complex.star_def, map_div₀, map_add, map_mul,
    map_neg, Complex.conj_ofReal, Complex.conj_I]
  rw [phase_alg _ _ _ _ _ hs]
  ring

/-- The characteristic function of the displaced operator. -/
lemma char_conj {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic
        (matOf (((Deq (zOf δ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
          Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)) ∘L A ∘L
          (((Deq (zOf δ)).symm : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
          Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)))) ξ =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) * oscillatorCharacteristic (matOf A) ξ := by
  rw [char_eq (isNuc_conj (Deq (zOf δ)) hA), char_eq hA, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h : (Deq (zOf δ)).symm (Dop (zetaOf ξ) (Deq (zOf δ) (l k))) =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) • Dop (zetaOf ξ) (l k) := by
    rw [Deq_symm_apply, Deq_apply, Dop_mul (zetaOf ξ), map_smul, Dop_mul, smul_smul, phase_eq,
      neg_add_cancel_comm_assoc]
  rw [LinearIsometryEquiv.inner_map_eq_flip, h, inner_smul_right]


/-! ### Uniform bounds -/

lemma matOf_norm_le {I : Type} (B : Hilbert I →L[ℂ] Hilbert I) (u v : I) :
    ‖matOf B u v‖ ≤ ‖B‖ := by
  unfold matOf
  calc ‖(B (bv v)) u‖ ≤ ‖B (bv v)‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖B‖ * ‖(bv v : Hilbert I)‖ := B.le_opNorm _
    _ = ‖B‖ := by rw [norm_bv, mul_one]

lemma matOf_eq_adjoint {I : Type} (B : Hilbert I →L[ℂ] Hilbert I) (u v : I) :
    matOf B u v = star ((ContinuousLinearMap.adjoint B (bv u)) v) := by
  rw [← inner_bv_right, ContinuousLinearMap.adjoint_inner_left, inner_bv_left]
  rfl

/-- Rows of the matrix of a bounded operator are square summable, uniformly. -/
lemma matOf_row_bound {I : Type} (B : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I)
    (s : Finset I) : ∑ v ∈ s, ‖matOf B u v * y v‖ ≤ ‖B‖ * ‖y‖ := by
  have h := lp_cs (ContinuousLinearMap.adjoint B (bv u)) y
  calc ∑ v ∈ s, ‖matOf B u v * y v‖
      = ∑ v ∈ s, ‖(ContinuousLinearMap.adjoint B (bv u)) v‖ * ‖y v‖ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [norm_mul, matOf_eq_adjoint, norm_star]
    _ ≤ ∑' v, ‖(ContinuousLinearMap.adjoint B (bv u)) v‖ * ‖y v‖ :=
        h.1.sum_le_tsum s fun _ _ => by positivity
    _ ≤ ‖ContinuousLinearMap.adjoint B (bv u)‖ * ‖y‖ := h.2
    _ ≤ ‖B‖ * ‖y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖ContinuousLinearMap.adjoint B (bv u)‖
            ≤ ‖ContinuousLinearMap.adjoint B‖ * ‖(bv u : Hilbert I)‖ :=
              (ContinuousLinearMap.adjoint B).le_opNorm _
          _ = ‖B‖ := by rw [norm_bv, mul_one, LinearIsometryEquiv.norm_map]

/-- The diagonal of the matrix of a nuclear operator is absolutely summable, with the nuclear
bound. -/
lemma isNuc_diag_bound {I : Type} {N : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc N l r) (s : Finset I) :
    ∑ u ∈ s, ‖matOf N u u‖ ≤ ∑' k, ‖l k‖ * ‖r k‖ := by
  have hk : ∀ u, Summable (fun k => ‖l k u‖ * ‖r k u‖) := fun u =>
    Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _)
        (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (norm_nonneg _)) h.1
  have h1 : ∀ u, ‖matOf N u u‖ ≤ ∑' k, ‖l k u‖ * ‖r k u‖ := by
    intro u
    rw [← (isNuc_entry h u u).tsum_eq]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · simpa using hk u
    · refine tsum_congr fun k => ?_
      simp
  calc ∑ u ∈ s, ‖matOf N u u‖ ≤ ∑ u ∈ s, ∑' k, ‖l k u‖ * ‖r k u‖ :=
        Finset.sum_le_sum fun u _ => h1 u
    _ = ∑' k, ∑ u ∈ s, ‖l k u‖ * ‖r k u‖ := (Summable.tsum_finsetSum fun u _ => hk u).symm
    _ ≤ ∑' k, ‖l k‖ * ‖r k‖ := by
        refine Summable.tsum_le_tsum (fun k => ?_) (summable_sum fun u _ => hk u) h.1
        exact ((lp_cs (l k) (r k)).1.sum_le_tsum s (fun _ _ => by positivity)).trans
          (lp_cs (l k) (r k)).2

/-! ### Exchange of a bounded series with an integral -/

lemma fubini_bdd {Ω : Type} [MeasurableSpace Ω] (γ : Measure Ω) [IsFiniteMeasure γ]
    {ι : Type} [Countable ι] (F : ι → Ω → ℂ) (C : ℝ) (hm : ∀ i, Measurable (F i))
    (hb : ∀ x (s : Finset ι), ∑ i ∈ s, ‖F i x‖ ≤ C) :
    Measurable (fun x => ∑' i, F i x) ∧ (∀ x, Summable (fun i => F i x)) ∧
      Integrable (fun x => ∑' i, F i x) γ ∧
      HasSum (fun i => ∫ x, F i x ∂γ) (∫ x, ∑' i, F i x ∂γ) := by
  have hsum : ∀ x, Summable (fun i => ‖F i x‖) := fun x =>
    summable_of_sum_le (fun _ => norm_nonneg _) (hb x)
  have hsum' : ∀ x, Summable (fun i => F i x) := fun x => (hsum x).of_norm
  have hle : ∀ i x, ‖F i x‖ ≤ C := fun i x => by simpa using hb x {i}
  have hint : ∀ i, Integrable (F i) γ := fun i =>
    Integrable.of_bound (hm i).aestronglyMeasurable C (Filter.Eventually.of_forall (hle i))
  have hmeas : Measurable (fun x => ∑' i, F i x) := by
    refine measurable_of_tendsto_metrizable' Filter.atTop
      (f := fun (s : Finset ι) x => ∑ i ∈ s, F i x)
      (fun s => Finset.measurable_sum s fun i _ => hm i) ?_
    exact tendsto_pi_nhds.mpr fun x => (hsum' x).hasSum
  refine ⟨hmeas, hsum', ?_, ?_⟩
  · refine Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_tsum_le_tsum_norm (hsum x)).trans ((hsum x).tsum_le_of_sum_le (hb x))
  · refine hasSum_integral_of_summable_integral_norm hint ?_
    refine summable_of_sum_le (c := ∫ _, C ∂γ) (fun i => integral_nonneg fun _ => norm_nonneg _)
      fun s => ?_
    rw [← integral_finsetSum s fun i _ => (hint i).norm]
    exact integral_mono (integrable_finsetSum s fun i _ => (hint i).norm) (integrable_const C)
      fun x => hb x s

/-! ### Measurability of the displaced arrays -/

lemma dm_continuous (m k : ℕ) : Continuous (fun z : ℂ => displacementMatrix z m k) := by
  unfold displacementMatrix
  fun_prop

lemma Kd_measurable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (X : Ω → Fin n × Fin 2 → ℝ)
    (hX : ∀ a, Measurable (fun ω => X ω a)) (u w : Fin n → ℕ) :
    Measurable (fun ω => Kd (zOf (X ω)) u w) := by
  unfold Kd
  refine Finset.measurable_prod _ fun j _ => ?_
  refine (dm_continuous (u j) (w j)).measurable.comp ?_
  unfold zOf
  have h0 := hX (j, 0)
  have h1 := hX (j, 1)
  fun_prop

lemma Dop_measurable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (X : Ω → Fin n × Fin 2 → ℝ)
    (hX : ∀ a, Measurable (fun ω => X ω a)) (y : Hilbert (Fin n → ℕ)) (u : Fin n → ℕ) :
    Measurable (fun ω => ((Dop (zOf (X ω)) y) u : ℂ)) := by
  refine measurable_of_tendsto_metrizable' Filter.atTop
    (f := fun (s : Finset (Fin n → ℕ)) ω => ∑ w ∈ s, y w * Kd (zOf (X ω)) u w)
    (fun s => Finset.measurable_sum s fun w _ => (Kd_measurable X hX u w).const_mul _) ?_
  exact tendsto_pi_nhds.mpr fun ω => Dop_apply (zOf (X ω)) y u

/-! ### The displaced operators -/

/-- The conjugate `D(z_δ) A D(z_δ)⁻¹` of an operator by the displacement shifting the mean by `δ`. -/
def cj {n : ℕ} (A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (δ : Fin n × Fin 2 → ℝ) : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ) :=
  ((Deq (zOf δ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
    Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)) ∘L A ∘L
    (((Deq (zOf δ)).symm : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
      Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))

lemma cj_isNuc {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ : Fin n × Fin 2 → ℝ) :
    IsNuc (cj A δ) (fun k => Deq (zOf δ) (l k)) (fun k => Deq (zOf δ) (r k)) :=
  isNuc_conj (Deq (zOf δ)) hA

lemma cj_norm_le {n : ℕ} (A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (δ : Fin n × Fin 2 → ℝ) : ‖cj A δ‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have h : ‖cj A δ x‖ = ‖A ((Deq (zOf δ)).symm x)‖ := by
    unfold cj
    simp
  rw [h]
  refine (A.le_opNorm _).trans (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map]

lemma cj_density {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (hd : IsDensity (matOf A))
    (δ : Fin n × Fin 2 → ℝ) : IsDensity (matOf (cj A δ)) :=
  density_conj (Deq (zOf δ)) hA hd

lemma cj_char {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf (cj A δ)) ξ =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) * oscillatorCharacteristic (matOf A) ξ :=
  char_conj hA δ ξ

lemma cj_measurable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (X : Ω → Fin n × Fin 2 → ℝ)
    (hX : ∀ a, Measurable (fun ω => X ω a)) {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (u v : Fin n → ℕ) :
    Measurable (fun ω => matOf (cj A (X ω)) u v) := by
  refine measurable_of_tendsto_metrizable' Filter.atTop
    (f := fun (s : Finset ℕ) ω => ∑ k ∈ s,
      (Dop (zOf (X ω)) (l k)) u * star ((Dop (zOf (X ω)) (r k)) v))
    (fun s => Finset.measurable_sum s fun k _ =>
      (Dop_measurable X hX (l k) u).mul
        (continuous_star.measurable.comp (Dop_measurable X hX (r k) v))) ?_
  exact tendsto_pi_nhds.mpr fun ω => isNuc_entry (cj_isNuc hA (X ω)) u v

/-- The row sums of the Weyl pairing. -/
lemma row_hasSum {n : ℕ} (B : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (ξ : Fin n × Fin 2 → ℝ) (u : Fin n → ℕ) :
    HasSum (fun v => matOf B u v * oscillatorWeylKernel ξ v u)
      (matOf (B ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u) := by
  have h := clm_apply_hasSum B (Dop (zetaOf ξ) (bv u)) u
  have h' : matOf (B ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
      Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u = (B (Dop (zetaOf ξ) (bv u))) u := rfl
  rw [h']
  refine h.congr_fun fun v => ?_
  rw [Dop_bv, colV_apply, mul_comm]
  rfl

lemma norm_colV {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : ‖colV z w‖ = 1 :=
  (colV_orthonormal z).1 w

/-- Uniform bound for the inner series of the Weyl pairing of the displaced arrays. -/
lemma inner_bound {n : ℕ} (A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (δ ξ : Fin n × Fin 2 → ℝ) (u : Fin n → ℕ) (s : Finset (Fin n → ℕ)) :
    ∑ v ∈ s, ‖matOf (cj A δ) u v * oscillatorWeylKernel ξ v u‖ ≤ ‖A‖ := by
  have h := matOf_row_bound (cj A δ) (colV (zetaOf ξ) u) u s
  rw [norm_colV, mul_one] at h
  exact h.trans (cj_norm_le A δ)

/-- Uniform bound for the outer series of the Weyl pairing of the displaced arrays. -/
lemma outer_bound {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ ξ : Fin n × Fin 2 → ℝ)
    (s : Finset (Fin n → ℕ)) :
    ∑ u ∈ s, ‖∑' v, matOf (cj A δ) u v * oscillatorWeylKernel ξ v u‖ ≤ ∑' k, ‖l k‖ * ‖r k‖ := by
  have h := isNuc_diag_bound (isNuc_comp (Deq (zetaOf ξ)) (cj_isNuc hA δ)) s
  simp only [LinearIsometryEquiv.norm_map] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [(row_hasSum (cj A δ) ξ u).tsum_eq]

/-- Uniform bound for the diagonal of the displaced arrays. -/
lemma diag_bound {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ : Fin n × Fin 2 → ℝ)
    (s : Finset (Fin n → ℕ)) :
    ∑ u ∈ s, ‖matOf (cj A δ) u u‖ ≤ ∑' k, ‖l k‖ * ‖r k‖ := by
  have h := isNuc_diag_bound (cj_isNuc hA δ) s
  simpa only [LinearIsometryEquiv.norm_map] using h

/-! ### Mixing displaced copies of a state -/

/-- The mixture of the displaced copies `D(X ω) ρ D(X ω)⁻¹` of a state over a probability space
is a state, with characteristic function `E[exp(i ξ·X)] χ_ρ(ξ)`. -/
lemma mix_main {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (γ : Measure Ω)
    [IsProbabilityMeasure γ] (X : Ω → Fin n × Fin 2 → ℝ) (hX : ∀ a, Measurable (fun ω => X ω a))
    (ρ : State (Occupation (Fin n))) {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (hAm : matOf A = ρ.coefficients) :
    ∃ ρ' : State (Occupation (Fin n)), (∀ u v, ρ'.coefficients u v =
      ∫ ω, matOf (cj A (X ω)) u v ∂γ) ∧ ∀ ξ : Fin n × Fin 2 → ℝ,
      oscillatorCharacteristic ρ'.coefficients ξ =
        (∫ ω, Complex.exp (Complex.I * (meanForm (X ω) ξ : ℂ)) ∂γ) *
          oscillatorCharacteristic ρ.coefficients ξ := by
  have hAd : IsDensity (matOf A) := hAm ▸ ρ.density
  have hmeas : ∀ u v, Measurable (fun ω => matOf (cj A (X ω)) u v) := cj_measurable X hX hA
  have hint : ∀ u v, Integrable (fun ω => matOf (cj A (X ω)) u v) γ := fun u v =>
    Integrable.of_bound (hmeas u v).aestronglyMeasurable ‖A‖
      (Filter.Eventually.of_forall fun ω => (matOf_norm_le _ u v).trans (cj_norm_le A (X ω)))
  have hdens : ∀ ω, IsDensity (matOf (cj A (X ω))) := fun ω => cj_density hA hAd (X ω)
  set R : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ := fun u v => ∫ ω, matOf (cj A (X ω)) u v ∂γ with hR
  -- positivity
  have hpsd : ∀ (s : Finset (Fin n → ℕ)) (z : (Fin n → ℕ) → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * R i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * R i j * z j).re := by
    intro s z
    have hQint : Integrable (fun ω => ∑ i ∈ s, ∑ j ∈ s,
        star (z i) * matOf (cj A (X ω)) i j * z j) γ :=
      integrable_finsetSum s fun i _ => integrable_finsetSum s fun j _ =>
        ((hint i j).const_mul _).mul_const _
    have hQ : ∑ i ∈ s, ∑ j ∈ s, star (z i) * R i j * z j =
        ∫ ω, ∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf (cj A (X ω)) i j * z j ∂γ := by
      rw [integral_finsetSum s fun i _ => integrable_finsetSum s fun j _ =>
        ((hint i j).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum s fun j _ => ((hint i j).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, integral_const_mul]
    rw [hQ]
    have him := Complex.imCLM.integral_comp_comm hQint
    have hre := Complex.reCLM.integral_comp_comm hQint
    simp only [Complex.imCLM_apply, Complex.reCLM_apply] at him hre
    rw [← him, ← hre]
    refine ⟨?_, integral_nonneg fun ω => ((hdens ω).2.1 s z).2⟩
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => ((hdens ω).2.1 s z).1)]
    simp
  -- trace
  obtain ⟨-, hds, hdint, hdsum⟩ := fubini_bdd γ (fun u ω => matOf (cj A (X ω)) u u)
    (∑' k, ‖l k‖ * ‖r k‖) (fun u => hmeas u u) (fun ω s => diag_bound hA (X ω) s)
  have htr1 : ∀ ω, (∑' u, matOf (cj A (X ω)) u u).re = 1 := by
    intro ω
    rw [Complex.re_tsum (hds ω)]
    exact (hdens ω).2.2.2
  have htr : HasSum (fun u => (R u u).re) 1 := by
    have h := Complex.hasSum_re hdsum
    have hre := Complex.reCLM.integral_comp_comm hdint
    simp only [Complex.reCLM_apply] at hre
    rw [← hre, integral_congr_ae (Filter.Eventually.of_forall htr1)] at h
    simpa using h
  have hRd : IsDensity R := isDensity_of_posSemidef R hpsd htr.summable htr.tsum_eq
  refine ⟨⟨R, hRd⟩, fun _ _ => rfl, fun ξ => ?_⟩
  -- the characteristic function
  have hin : ∀ u, Measurable (fun ω => ∑' v, matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u) ∧
      HasSum (fun v => R u v * oscillatorWeylKernel ξ v u)
        (∫ ω, ∑' v, matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u ∂γ) := by
    intro u
    obtain ⟨hm, -, -, hs⟩ := fubini_bdd γ
      (fun v ω => matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u) ‖A‖
      (fun v => (hmeas u v).mul_const _) (fun ω s => inner_bound A (X ω) ξ u s)
    refine ⟨hm, hs.congr_fun fun v => ?_⟩
    exact (integral_mul_const _ _).symm
  obtain ⟨-, -, -, hout⟩ := fubini_bdd γ
    (fun u ω => ∑' v, matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u)
    (∑' k, ‖l k‖ * ‖r k‖) (fun u => (hin u).1) (fun ω s => outer_bound hA (X ω) ξ s)
  have hchi : ∀ ω, ∑' u, ∑' v, matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u =
      Complex.exp (Complex.I * (meanForm (X ω) ξ : ℂ)) * oscillatorCharacteristic (matOf A) ξ :=
    fun ω => cj_char hA (X ω) ξ
  rw [show oscillatorCharacteristic (State.mk R hRd).coefficients ξ =
    ∑' u, ∑' v, R u v * oscillatorWeylKernel ξ v u from rfl,
    tsum_congr fun u => (hin u).2.tsum_eq, hout.tsum_eq,
    integral_congr_ae (Filter.Eventually.of_forall hchi), integral_mul_const, hAm]

end
end GaussianLearningKL.Fock

end

section

open GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory BosonicLearn BosonicResources
open scoped Matrix ENNReal
namespace GaussianLearningKL

noncomputable section

def posShift {n : ℕ} (x : Fin n → ℝ) (a : Fin n × Fin 2) : ℝ :=
  if a.2=0 then x a.1 else 0

def momShift {n : ℕ} (x : Fin n → ℝ) (a : Fin n × Fin 2) : ℝ :=
  if a.2=0 then 0 else x a.1

def qnorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

def ketOp {I : Type} (ψ : Hilbert I) := (innerSL ℂ ψ).smulRight ψ

def ketSeq {I : Type} (ψ : Hilbert I) (k : ℕ) : Hilbert I := if k=0 then ψ else 0

theorem ket_nuc {I : Type} (ψ : Hilbert I) : IsNuc (ketOp ψ) (ketSeq ψ) (ketSeq ψ) := by
  have hk (k : ℕ) : ‖ketSeq ψ k‖ * ‖ketSeq ψ k‖ = if k=0 then ‖ψ‖*‖ψ‖ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  refine ⟨by simp_rw [hk]; exact (hasSum_ite_eq 0 _).summable, fun x => ?_⟩
  have hx (k : ℕ) : inner ℂ (ketSeq ψ k) x • ketSeq ψ k =
      if k=0 then inner ℂ ψ x • ψ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  simp_rw [hx]
  exact hasSum_ite_eq 0 _

theorem ket_matrix {I : Type} (ψ : Hilbert I) : matOf (ketOp ψ) = rankOne ψ := by
  funext u v
  simp [matOf, ketOp, rankOne, inner_bv_right, mul_comm]

theorem ket_char {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (rankOne ψ) ξ = inner ℂ ψ (Dop (zetaOf ξ) ψ) := by
  rw [← ket_matrix, char_eq (ket_nuc ψ)]
  have h (k : ℕ) : inner ℂ (ketSeq ψ k) (Dop (zetaOf ξ) (ketSeq ψ k)) =
      if k=0 then inner ℂ ψ (Dop (zetaOf ξ) ψ) else 0 := by
    by_cases hn : k=0 <;> simp [ketSeq,hn]
  simp_rw [h]
  simp

def ketOrbit {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (x : Fin n → ℝ) :
    Hilbert (Occupation (Fin n)) := Dop (zOf (momShift x)) ψ

theorem ket_orbit_gram {n : ℕ} (L : ℝ) (ρ : State (Occupation (Fin n)))
    (ψ : Hilbert (Occupation (Fin n))) (hψ : ρ.coefficients = rankOne ψ)
    (hρ : IsGaussianState ρ 0 (baseCov n (L/2) (L⁻¹/2))) (x y : Fin n → ℝ) :
    inner ℂ (ketOrbit ψ x) (ketOrbit ψ y) = (Real.exp (-(L/4) * qnorm (x-y)) : ℂ) := by
  have hz : -zOf (momShift x) + zOf (momShift y) = zetaOf (posShift (y-x)) := by
    funext i
    simp [zOf, zetaOf, momShift, posShift]
    ring
  have hp : ph (-zOf (momShift x)) (zOf (momShift y)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    change Complex.exp _ = 1
    rw [← Complex.exp_zero]
    congr 1
    simp [zOf,momShift,Complex.conj_I]
    ring
  have hg := hρ.2 (posShift (y-x))
  change oscillatorCharacteristic _ _ =
    Complex.exp (((-varianceForm (gamma n (L/2) (L⁻¹/2)) (posShift (y-x))/4 : ℝ) : ℂ) +
      Complex.I * (meanForm 0 (posShift (y-x)) : ℂ)) at hg
  change inner ℂ (Deq (zOf (momShift x)) ψ) (ketOrbit ψ y) = _
  rw [LinearIsometryEquiv.inner_map_eq_flip, Deq_symm_apply, ketOrbit, Dop_mul, hp, one_smul,
    hz, ← ket_char, ← hψ, hg]
  simp [variance_base, posShift, meanForm, qnorm]
  congr 1
  push_cast
  rw [← Finset.mul_sum]
  ring_nf
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem squeezed_pure_base (n : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∃ (ρ : State (Occupation (Fin n))) (ψ : Hilbert (Occupation (Fin n))),
      ‖ψ‖ = 1 ∧ ρ.coefficients = rankOne ψ ∧ IsGaussianState ρ 0 (baseCov n (L/2) (L⁻¹/2)) := by
  obtain ⟨ρ,hρ⟩ := squeezed_base_exists n L hL
  have hd : (baseCov n (L/2) (L⁻¹/2)).det = (1/4 : ℝ)^n := by
    rw [baseCov, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul]
    simp only [Fintype.card_fin, Matrix.det_one, mul_one, ← mul_pow]
    congr 1
    have h : 0 < L := by linarith
    field_simp
    norm_num
  obtain ⟨ψ,h1,h2⟩ := (pure_iff_det ρ 0 _ hρ).mpr hd
  exact ⟨ρ,ψ,h1,h2,hρ⟩

end
end GaussianLearningKL

end

section

open scoped InnerProductSpace
namespace GaussianLearningKL

/-- A radial Gaussian family has an exact support test for the span of the vectors
indexed by a Euclidean subspace.  The Pythagorean identity is written in terms of
the squared norm Q to accommodate both coordinate and Euclidean models. -/
theorem radial_gaussian_test {X H : Type} [Sub X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (f : X → H) (P : X → X) (Q : X → ℝ) (c : ℝ)
    (hgram : ∀ x y, inner ℂ (f x) (f y) = (Real.exp (-c * Q (x-y)) : ℂ))
    (hsplit : ∀ x y, Q (P y - x) = Q (P y-P x) + Q (x-P x)) :
    ∃ V : H →L[ℂ] H, ‖V‖ ≤ 1 ∧ ∀ x,
      inner ℂ (f x) (V (f x)) = (Real.exp (-(2*c) * Q (x-P x)) : ℂ) := by
  let B := Submodule.span ℂ (Set.range (fun x => f (P x)))
  let K := B.topologicalClosure
  have : K.HasOrthogonalProjection := by dsimp [K]; infer_instance
  refine ⟨K.starProjection, K.starProjection_norm_le, fun x => ?_⟩
  let d : ℂ := (Real.exp (-c * Q (x-P x)) : ℝ)
  have hmem : f (P x) ∈ K :=
    B.le_topologicalClosure (Submodule.subset_span ⟨x,rfl⟩)
  have horth : f x-d • f (P x) ∈ Kᗮ := by
    rw [show Kᗮ = Bᗮ by exact Submodule.orthogonal_closure B]
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (p := fun y _ => inner ℂ y (f x-d • f (P x)) = 0)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨y,rfl⟩
      rw [inner_sub_right, inner_smul_right, hgram, hgram, hsplit, mul_add, Real.exp_add]
      simp [d, mul_comm]
    · simp
    · intro a b _ _ ha hb
      exact (inner_add_left _ _ _).trans (by rw [ha,hb,add_zero])
    · intro a y _ hy
      exact (inner_smul_left _ _ _).trans (by rw [hy,mul_zero])
  rw [Submodule.eq_starProjection_of_mem_orthogonal (K.smul_mem d hmem) horth, inner_smul_right, hgram]
  change (Real.exp _ : ℂ) * (Real.exp _ : ℂ) = _
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

end GaussianLearningKL

end

section

open GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (traceSize IsTraceClass NuclearExpansion rankOne)
open BosonicLearn MeasureTheory
open scoped ENNReal
namespace GaussianLearningKL
noncomputable section

def testPair {I : Type} (V : Hilbert I →L[ℂ] Hilbert I) (X : Matrix I I ℂ) : ℂ :=
  ∑' u, ∑' v, X v u * matOf V u v

private theorem matrix_pair_sums {I : Type} (V : Hilbert I →L[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (hA : IsNuc A l r) :
    (∀ u, Summable (fun v => matOf A v u * matOf V u v)) ∧
    HasSum (fun u => ∑' v, matOf A v u * matOf V u v)
      (∑' k, inner ℂ (r k) (V (l k))) := by
  have hh (u : I) : HasSum (fun v => matOf A v u * matOf V u v) (matOf (V ∘L A) u u) :=
    clm_apply_hasSum V (A (bv u)) u
  have hW : IsNuc (V ∘L A) (fun k => V (l k)) r := by
    constructor
    · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (hA.1.mul_left ‖V‖)
      calc ‖V (l k)‖ * ‖r k‖ ≤ (‖V‖*‖l k‖)*‖r k‖ :=
          mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _)
        _ = _ := mul_assoc _ _ _
    · intro x
      simpa using V.hasSum (hA.2 x)
  exact ⟨fun u => (hh u).summable, (isNuc_trace hW).congr_fun fun u => (hh u).tsum_eq⟩

private theorem testPair_traceSize {I : Type} (V : Hilbert I →L[ℂ] Hilbert I) (hV : ‖V‖ ≤ 1)
    (X : Matrix I I ℂ) : ENNReal.ofReal ‖testPair V X‖ ≤ traceSize X := by
  unfold traceSize
  refine le_iInf fun e : NuclearExpansion X => ?_
  let A := nucOp e.left e.right
  have hA := nucOp_isNuc e.left e.right e.summable
  have hm : matOf A = X := by
    funext u v
    exact (isNuc_entry hA u v).tsum_eq.symm.trans (e.coefficients u v).symm
  have h (k : ℕ) : ‖inner ℂ (e.right k) (V (e.left k))‖ ≤ ‖e.left k‖ * ‖e.right k‖ := by
    calc ‖inner ℂ (e.right k) (V (e.left k))‖ ≤ ‖V (e.left k)‖ * ‖e.right k‖ := by
           simpa [mul_comm] using norm_inner_le_norm (e.right k) (V (e.left k))
      _ ≤ _ := by
        gcongr
        exact (V.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hV (norm_nonneg (e.left k)))
  have he : testPair V X = ∑' k, inner ℂ (e.right k) (V (e.left k)) :=
    (congrArg (testPair V) hm.symm).trans (matrix_pair_sums V hA).2.tsum_eq
  rw [he]
  exact ENNReal.ofReal_le_ofReal <| (norm_tsum_le_tsum_norm
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h e.summable)).trans
      ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h e.summable).tsum_le_tsum h e.summable)

theorem testPair_sub_le {I : Type} (V : Hilbert I →L[ℂ] Hilbert I) (hV : ‖V‖ ≤ 1)
    (X Y : Matrix I I ℂ) (hX : IsTraceClass X) (hY : IsTraceClass Y) :
    ENNReal.ofReal (‖testPair V X-testPair V Y‖/2) ≤ traceDist X Y := by
  obtain ⟨A,l,r,hA,rfl⟩ := exists_op X hX
  obtain ⟨B,l',r',hB,rfl⟩ := exists_op Y hY
  have h1 := matrix_pair_sums V hA
  have h2 := matrix_pair_sums V hB
  have he : testPair V (matOf A-matOf B) = testPair V (matOf A) - testPair V (matOf B) := by
    unfold testPair
    simp only [Matrix.sub_apply, sub_mul]
    simp_rw [fun u => (h1.1 u).tsum_sub (h2.1 u)]
    exact h1.2.summable.tsum_sub h2.2.summable
  rw [← he, ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2), traceDist]
  norm_num only [ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_div_right (testPair_traceSize V hV _) _

/-- A bounded test evaluated on a barycenter of unit rank-one projectors is its
classical expectation.  Measurability only needs the coordinates of the vectors. -/
theorem testPair_barycenter {I Ω : Type} [Countable I] [MeasurableSpace Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ] (f : Ω → Hilbert I)
    (hN : ∀ x, ‖f x‖ = 1) (hf : ∀ i, Measurable (fun x => f x i))
    (V : Hilbert I →L[ℂ] Hilbert I) :
    testPair V (fun i j => ∫ x, rankOne (f x) i j ∂γ) =
      ∫ x, inner ℂ (f x) (V (f x)) ∂γ := by
  let F (u v : I) (x : Ω) := rankOne (f x) v u * matOf V u v
  have hrow (u : I) (x : Ω) : HasSum (fun v => F u v x) (star (f x u)*(V (f x)) u) := by
    refine ((clm_apply_hasSum V (f x) u).mul_left (star ((f x) u))).congr_fun fun v => ?_
    dsimp [F,rankOne,matOf]
    ring
  have hs (u : I) : Measurable (fun x => ∑' v, F u v x) ∧
      HasSum (fun v => (∫ x, rankOne (f x) v u ∂γ) * matOf V u v)
        (∫ x, ∑' v, F u v x ∂γ) := by
    have hb (x : Ω) (s : Finset I) : ∑ v ∈ s, ‖F u v x‖ ≤ ‖V‖ := by
      have hp : ‖(f x) u‖ ≤ 1 := (lp.norm_apply_le_norm (by norm_num) _ _).trans (hN x).le
      calc ∑ v ∈ s, ‖F u v x‖ = (∑ v ∈ s, ‖matOf V u v * f x v‖) * ‖f x u‖ := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro v _
              simp [F,rankOne]
              ring
        _ ≤ (‖V‖ * ‖f x‖) * 1 := mul_le_mul (matOf_row_bound V (f x) u s) hp (norm_nonneg _) (by positivity)
        _ = _ := by rw [hN,mul_one,mul_one]
    obtain ⟨hm,-,-,h⟩ := fubini_bdd γ (F u) ‖V‖
      (fun v => ((hf v).mul (continuous_star.measurable.comp (hf u))).mul_const _) hb
    refine ⟨hm, h.congr_fun fun v => ?_⟩
    exact (integral_mul_const _ _).symm
  have hcol (x : Ω) : HasSum (fun u => ∑' v, F u v x) (inner ℂ (f x) (V (f x))) := by
    refine (lp.hasSum_inner (𝕜 := ℂ) (f x) (V (f x))).congr_fun fun u => ?_
    rw [(hrow u x).tsum_eq]
    simp [mul_comm]
  have hb (x : Ω) (s : Finset I) : ∑ u ∈ s, ‖∑' v, F u v x‖ ≤ ‖V‖ := by
    have hh := lp_cs (f x) (V (f x))
    calc ∑ u ∈ s, ‖∑' v, F u v x‖ = ∑ u ∈ s, ‖f x u‖ * ‖V (f x) u‖ := by
            simp_rw [fun u => (hrow u x).tsum_eq, norm_mul, norm_star]
      _ ≤ _ := ((hh.1.sum_le_tsum s (fun _ _ => by positivity)).trans hh.2).trans (by
        rw [hN,one_mul]
        exact (V.le_opNorm _).trans_eq (by rw [hN,mul_one]))
  obtain ⟨-,-,-,hout⟩ := fubini_bdd γ (fun u x => ∑' v, F u v x) ‖V‖ (fun u => (hs u).1) hb
  unfold testPair
  simp_rw [fun u => (hs u).2.tsum_eq, hout.tsum_eq, fun x => (hcol x).tsum_eq]

end
end GaussianLearningKL

end

section

open scoped Matrix
namespace GaussianLearningKL

theorem qnorm_eq_dot {n : ℕ} (x : Fin n → ℝ) : qnorm x = x ⬝ᵥ x := by
  simp [qnorm,dotProduct,sq]

theorem qnorm_smul {n : ℕ} (κ : ℝ) (x : Fin n → ℝ) : qnorm (κ • x) = κ^2 * qnorm x := by
  simp [qnorm,Finset.mul_sum,mul_pow]

theorem ortho_sq {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ*U=1) :
    (U*Uᵀ)*(U*Uᵀ)=U*Uᵀ := by
  rw [Matrix.mul_assoc U Uᵀ _, ← Matrix.mul_assoc Uᵀ U _, hU, Matrix.one_mul]

theorem pythag_projector {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ*U=1)
    (x y : Fin n → ℝ) :
    qnorm ((U*Uᵀ)*ᵥy-x) =
      qnorm ((U*Uᵀ)*ᵥy - (U*Uᵀ)*ᵥx) + qnorm (x-(U*Uᵀ)*ᵥx) := by
  let P := U*Uᵀ
  let w := x-P*ᵥx
  let v := P*ᵥ(y-x)
  have hzero : P*ᵥw=0 := by
    simp [w, Matrix.mulVec_sub, Matrix.mulVec_mulVec, P, ortho_sq U hU]
  have hsym : Pᵀ = P := by simp [P, Matrix.transpose_mul]
  have horth : v ⬝ᵥ w = 0 := by
    calc v ⬝ᵥ w = w ⬝ᵥ P *ᵥ (y-x) := dotProduct_comm ..
      _ = (y-x) ⬝ᵥ P*ᵥw := by rw [← Matrix.dotProduct_transpose_mulVec,hsym]
      _ = 0 := by rw [hzero,dotProduct_zero]
  have he : P*ᵥy-x=v-w := by dsimp [v,w]; rw [Matrix.mulVec_sub]; abel
  change qnorm (P*ᵥy-x) = qnorm (P*ᵥy-P*ᵥx) + qnorm w
  rw [he, ← Matrix.mulVec_sub]
  change qnorm (v-w)=qnorm v+qnorm w
  rw [qnorm_eq_dot,qnorm_eq_dot,qnorm_eq_dot,dotProduct_sub,sub_dotProduct v w v,sub_dotProduct v w w,horth,
    dotProduct_comm w v,horth]; ring

theorem cap_orthogonal_trace {n r : ℕ} (U V : Matrix (Fin n) (Fin r) ℝ) (hV : Vᵀ*V=1):
    (Vᵀ * (1-U*Uᵀ) * V).trace =
      (r:ℝ)-((Uᵀ*V)*(Uᵀ*V)ᵀ).trace := by
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.trace_sub,hV,Matrix.trace_one,Fintype.card_fin,
    Matrix.transpose_mul,Matrix.transpose_transpose]
  congr 1
  rw [Matrix.trace_mul_comm (Uᵀ*V), Matrix.mul_assoc Vᵀ, Matrix.mul_assoc Vᵀ]
  simp only [Matrix.mul_assoc]

end GaussianLearningKL

end

section

open GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open scoped Matrix ENNReal
namespace GaussianLearningKL
noncomputable section

def momMatrix {n r : ℕ} (κ : ℝ) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n × Fin 2) (Fin r) ℝ := fun a i => if a.2=0 then 0 else κ*U a.1 i

def disp {n r : ℕ} (κ : ℝ) (U : Matrix (Fin n) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    Fin n → ℝ := κ • (U *ᵥ (fun i => x i))

theorem disp_meas {n r : ℕ} (κ : ℝ) (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) :
    Measurable (fun x => disp κ U x i) := by
  dsimp [disp, Matrix.mulVec, dotProduct]
  fun_prop

private theorem mom_mulVec {n r : ℕ} (κ : ℝ) (U : Matrix (Fin n) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    momShift (disp κ U x) = momMatrix κ U *ᵥ (fun i => x i) := by
  funext a
  by_cases h : a.2=0 <;> simp [momShift, disp, momMatrix, Matrix.mulVec, dotProduct, h,
    Finset.mul_sum, mul_assoc]

private theorem variance_dot {i : Type} [Fintype i] (T : Matrix (i×Fin 2) (i×Fin 2) ℝ)
    (ξ : i×Fin 2 → ℝ) : varianceForm T ξ = ξ ⬝ᵥ (T *ᵥ ξ) := by
  simp [varianceForm, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private theorem matrix_characteristic {n r : ℕ} (D : Matrix (Fin n × Fin 2) (Fin r) ℝ)
    (ξ : Fin n × Fin 2 → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin r),
      Complex.exp (Complex.I * (meanForm (D *ᵥ (fun i => x i)) ξ : ℂ)) ∂stdGaussian _) =
      Complex.exp ((-(varianceForm (D*Dᵀ) ξ)/2 : ℝ) : ℂ) := by
  let z := WithLp.toLp 2 (Dᵀ *ᵥ ξ)
  have harg (x : EuclideanSpace ℝ (Fin r)) :
      meanForm (D *ᵥ (fun i => x i)) ξ = inner ℝ x z := by
    change ξ ⬝ᵥ D *ᵥ (fun i => x i) = _
    rw [← Matrix.dotProduct_transpose_mulVec]
    simp [z, dotProduct, PiLp.inner_apply, mul_comm]
  have hv : varianceForm (D*Dᵀ) ξ = ‖z‖^2 := by
    rw [variance_dot, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec]
    rw [EuclideanSpace.real_norm_sq_eq (z : EuclideanSpace ℝ (Fin r))]
    simp [z,dotProduct,pow_two]
  rw [hv]
  have hc := charFun_stdGaussian z
  rw [charFun_apply] at hc
  simpa only [harg,mul_comm Complex.I,Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_pow] using hc

theorem mom_cov {n r : ℕ} (L t κ : ℝ) (hκ : κ^2=t/(2*L)) (U : Matrix (Fin n) (Fin r) ℝ) :
    (fun a b => 2*squeezedCov L t U (quadrature a) (quadrature b)) =
      gamma n (L/2) (L⁻¹/2) + (2:ℝ) • (momMatrix κ U * (momMatrix κ U)ᵀ) := by
  funext a b
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  fin_cases j <;> fin_cases l <;>
    simp [gamma, quadrature, baseCov, squeezedCov, momMatrix, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Matrix.transpose_apply]
  · ring
  · have he (s : Fin r) : κ*U i s * (κ*U k s) = κ^2*(U i s * U k s) := by ring
    simp_rw [he]
    rw [← Finset.mul_sum,hκ]
    ring

private theorem displaced_ket_matrix {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (x : Fin n → ℝ) :
    matOf (cj (ketOp ψ) (momShift x)) = rankOne (ketOrbit ψ x) := by
  funext u v
  change (Deq _ (((inner ℂ ψ ((Deq _).symm (bv v))) : ℂ) • ψ)) u = _
  rw [map_smul, ← LinearIsometryEquiv.inner_map_eq_flip, inner_bv_right]
  simp [ketOrbit,rankOne,Deq_apply,mul_comm]

theorem squeezed_mixture {n r : ℕ} (L t κ : ℝ) (hκ : κ^2=t/(2*L))
    (U : Matrix (Fin n) (Fin r) ℝ) (ρ : State (Occupation (Fin n)))
    (ψ : Hilbert (Occupation (Fin n))) (hψ : ρ.coefficients = rankOne ψ)
    (hρ : IsGaussianState ρ 0 (baseCov n (L/2) (L⁻¹/2))) :
    ∃ σ : State (Occupation (Fin n)), IsGaussianState σ 0 (squeezedCov L t U) ∧
      σ.coefficients = fun i j => ∫ x : EuclideanSpace ℝ (Fin r),
        rankOne (ketOrbit ψ (disp κ U x)) i j ∂stdGaussian _ := by
  let D := momMatrix κ U
  let γ := gamma n (L/2) (L⁻¹/2)
  let X (x : EuclideanSpace ℝ (Fin r)) := momShift (disp κ U x)
  have hX (a) : Measurable (fun x => X x a) := by
    by_cases h : a.2=0 <;> simp [X,momShift,h,disp_meas]
  obtain ⟨σ,hσ,hχ⟩ := mix_main (stdGaussian _) X hX ρ (ket_nuc ψ) ((ket_matrix ψ).trans hψ.symm)
  refine ⟨σ,?_,?_⟩
  · unfold IsGaussianState
    change GaussianAt σ.coefficients 0 (fun a b => 2*squeezedCov L t U (quadrature a) (quadrature b))
    rw [mom_cov L t κ hκ U]
    apply gaussianAt_of_characteristic
    · simp [Matrix.transpose_add, gamma_symm, Matrix.transpose_mul]
    · intro ξ
      have hv : varianceForm (γ+(2:ℝ) • (D*Dᵀ)) ξ = varianceForm γ ξ + 2*varianceForm (D*Dᵀ) ξ := by
        simp only [variance_dot, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hc := hρ.2 ξ
      change oscillatorCharacteristic ρ.coefficients ξ =
        Complex.exp (((-varianceForm γ ξ / 4 : ℝ) : ℂ) + Complex.I*(meanForm 0 ξ : ℂ)) at hc
      change oscillatorCharacteristic _ _ = Complex.exp (((-varianceForm (γ+(2:ℝ) • (D*Dᵀ)) ξ/4 : ℝ) : ℂ) +
          Complex.I*(meanForm 0 ξ : ℂ))
      rw [hχ, hc]
      simp_rw [X,mom_mulVec]
      change (∫ x : EuclideanSpace ℝ (Fin r), Complex.exp (Complex.I * (meanForm (D *ᵥ (fun i => x i)) ξ : ℂ)) ∂_) * _ = _
      rw [matrix_characteristic, ← Complex.exp_add,hv]
      congr 1
      push_cast
      ring
  · funext i j
    rw [hσ]
    simp [X,displaced_ket_matrix]

end
end GaussianLearningKL

end

section

open GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped Matrix ENNReal
namespace GaussianLearningKL
noncomputable section

def residual {n r : ℕ} (U T : Matrix (Fin n) (Fin r) ℝ) := (1 - U*Uᵀ)*T

theorem residual_self {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ*U=1) : residual U U=0 := by
  rw [residual,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hU,Matrix.mul_one,sub_self]

theorem residual_gram {n r : ℕ} (U T : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ*U=1) :
    (residual U T)ᵀ * residual U T = Tᵀ * (1-U*Uᵀ)*T := by
  let P := U*Uᵀ
  have hsym : (1-P)ᵀ = 1-P := by simp [P,Matrix.transpose_mul]
  have he : (1-P)*(1-P)=1-P := by
    rw [sub_mul,one_mul,mul_sub,mul_one,ortho_sq U hU]
    abel
  change ((1-P)*T)ᵀ * ((1-P)*T) = Tᵀ*(1-P)*T
  rw [Matrix.transpose_mul,hsym,Matrix.mul_assoc,← Matrix.mul_assoc (1-P),he,Matrix.mul_assoc]

theorem residual_disp {n r : ℕ} (U T : Matrix (Fin n) (Fin r) ℝ) (κ : ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    disp κ T x - (U*Uᵀ)*ᵥdisp κ T x = κ • ((residual U T)*ᵥ x.ofLp) := by
  simp only [disp,residual,Matrix.mulVec_smul,← smul_sub,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]

/-- The test that projects onto the span of momentum-displaced squeezed vacua indexed
by ran U. Its acceptance probability on any packed mixture is an elementary Gaussian average. -/
theorem packing_test {n r : ℕ} (L t κ : ℝ) (hL : 0<L) (hκ : κ^2=t/(2*L))
    (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ*U=1) (ρ : State (Occupation (Fin n)))
    (ψ : Hilbert (Occupation (Fin n))) (h1 : ‖ψ‖=1) (hψ : ρ.coefficients=rankOne ψ)
    (hρ : IsGaussianState ρ 0 (baseCov n (L/2) (L⁻¹/2))) :
    ∃ W : Hilbert (Occupation (Fin n)) →L[ℂ] Hilbert (Occupation (Fin n)), ‖W‖ ≤ 1 ∧
      ∀ (T : Matrix (Fin n) (Fin r) ℝ) (σ : State (Occupation (Fin n))),
        (σ.coefficients = fun i j => ∫ x : EuclideanSpace ℝ (Fin r),
          rankOne (ketOrbit ψ (disp κ T x)) i j ∂stdGaussian _) →
        testPair W σ.coefficients = ((∫ x : EuclideanSpace ℝ (Fin r),
          Real.exp (-(t/4)*qnorm ((residual U T)*ᵥ x.ofLp)) ∂stdGaussian _ : ℝ) : ℂ) := by
  obtain ⟨W,hW,htest⟩ := radial_gaussian_test (ketOrbit ψ) (fun x => (U*Uᵀ)*ᵥx)
    qnorm (L/4) (ket_orbit_gram L ρ ψ hψ hρ) (pythag_projector U hU)
  refine ⟨W,hW,fun T σ hσ => ?_⟩
  have hm (i) : Measurable (fun x => ketOrbit ψ (disp κ T x) i) := by
    apply Dop_measurable
    intro a
    by_cases h : a.2=0 <;> simp [momShift,h,disp_meas]
  have hnorm (x) : ‖ketOrbit ψ (disp κ T x)‖ = 1 := by simp [ketOrbit,h1]
  rw [hσ,testPair_barycenter (stdGaussian _) _ hnorm hm W, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [htest,residual_disp,qnorm_smul,hκ]
  congr 2
  field_simp

end
end GaussianLearningKL

end

section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
namespace GaussianLearningKL
noncomputable section

private def qf {d : Type} [Fintype d] (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :=
  x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)

private def nf {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ) : ℝ :=
  1 / Real.sqrt ((2 * Real.pi)^Fintype.card d * S.det)

private def densityFn {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ)
    (x : EuclideanSpace ℝ d) := nf S * Real.exp (-(1/2)*qf S⁻¹ x)

private theorem integral_density {d : Type} [Fintype d] [DecidableEq d] (S : Matrix d d ℝ)
    (hS : S.PosDef) (f : EuclideanSpace ℝ d → ℝ) :
    ∫ x, f x ∂multivariateGaussian 0 S = ∫ x, densityFn S x * f x := by
  have hpos (x) : 0 ≤ densityFn S x := by dsimp [densityFn,nf]; positivity
  have hmeas : Measurable (densityFn S) := by
    unfold densityFn qf
    simp only [Matrix.mulVec,dotProduct]
    fun_prop
  have h := BosonicResources.multivariateGaussian_density 0 S hS
  have he : multivariateGaussian 0 S =
      volume.withDensity (fun x => ENNReal.ofReal (densityFn S x)) := by simpa [densityFn,nf,qf] using h
  rw [he, integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal (by simp)]
  simp [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]

/-- Laplace transform of a positive quadratic form under the standard multivariate Gaussian. -/
theorem stdGaussian_quadratic_laplace {d : Type} [Fintype d] [DecidableEq d]
    (B : Matrix d d ℝ) (hB : B.PosSemidef) :
    (∫ x : EuclideanSpace ℝ d, Real.exp (-(1/2)*(x.ofLp ⬝ᵥ (B*ᵥx.ofLp))) ∂stdGaussian _) =
      1/Real.sqrt (1+B).det := by
  let A := (1 : Matrix d d ℝ)+B
  have hA : A.PosDef := Matrix.PosDef.one.add_posSemidef hB
  let _ := hA.isUnit.invertible
  have ha := hA.det_pos
  have hpi : 0 < (2*Real.pi)^Fintype.card d := by positivity
  have hn : nf (1 : Matrix d d ℝ) = (1/Real.sqrt A.det) * nf A⁻¹ := by
    simp only [nf,Matrix.det_one,mul_one,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    rw [Real.sqrt_mul hpi.le, Real.sqrt_inv]
    have hs := Real.sqrt_pos.mpr ha
    have hs2 := Real.sqrt_pos.mpr hpi
    field_simp
  have hex (x : EuclideanSpace ℝ d) :
      densityFn 1 x * Real.exp (-(1/2)*qf B x) = (1/Real.sqrt A.det)*densityFn A⁻¹ x := by
    have hq : qf A x = qf 1 x + qf B x := by simp [qf,A,Matrix.add_mulVec,dotProduct_add]
    simp only [densityFn, inv_one, Matrix.inv_inv_of_invertible,hn,hq]
    rw [show (1 / √A.det * nf A⁻¹ * Real.exp (-(1/2)*qf 1 x)) * Real.exp (-(1/2)*qf B x) =
      (1 / √A.det * nf A⁻¹) * (Real.exp (-(1/2)*qf 1 x) * Real.exp (-(1/2)*qf B x)) by ring,
      ← Real.exp_add, mul_add, mul_assoc]
  have hnorm : ∫ x, densityFn A⁻¹ x = 1 := by
    simpa using (integral_density A⁻¹ hA.inv (fun _ => 1)).symm
  change (∫ x, Real.exp (-(1/2)*qf B x) ∂stdGaussian _) = _
  rw [← multivariateGaussian_zero_one,integral_density _ Matrix.PosDef.one]
  simp_rw [hex, integral_const_mul,hnorm,mul_one]
  rfl

end
end GaussianLearningKL

end

section

open scoped Matrix
namespace GaussianLearningKL

private theorem one_add_sum_le_prod {d : Type} [Fintype d] (a : d → ℝ) (ha : ∀ i, 0 ≤ a i)
    (s : Finset d) : 1+∑ i ∈ s, a i ≤ ∏ i ∈ s, (1+a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hsum : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j _ => ha j
    calc 1+(a i+∑ j ∈ s, a j) ≤ (1+a i)*(1+∑ j ∈ s, a j) := by nlinarith [mul_nonneg (ha i) hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [ha i])

/-- The trace is the first nonconstant elementary symmetric term. -/
theorem one_add_trace_le_det {d : Type} [Fintype d] [DecidableEq d] (B : Matrix d d ℝ)
    (hB : B.PosSemidef) : 1+B.trace ≤ (1+B).det := by
  let F := Unitary.conjStarAlgAut ℝ _ hB.1.eigenvectorUnitary
  let e := hB.1.eigenvalues
  have he : B = F (Matrix.diagonal e) := by simpa [F,e] using hB.1.spectral_theorem
  have htr : B.trace = ∑ i, e i := by
    rw [he]
    simp only [F,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul,Matrix.trace_diagonal]
  have hd : (1+B).det = ∏ i, (1+e i) := by
    rw [he, ← map_one F, ← map_add]
    have hdiag : (1 : Matrix d d ℝ)+Matrix.diagonal e = Matrix.diagonal (fun i => 1+e i) := by
      rw [← Matrix.diagonal_one,← Matrix.diagonal_add]
    rw [hdiag]
    simp only [F,Unitary.conjStarAlgAut_apply,Matrix.det_mul]
    rw [mul_right_comm,← Matrix.det_mul,← Unitary.coe_star,Unitary.coe_mul_star_self,Matrix.det_one,one_mul,
      Matrix.det_diagonal]
  rw [htr,hd]
  exact one_add_sum_le_prod e hB.eigenvalues_nonneg Finset.univ

end GaussianLearningKL

end

section

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped Matrix ENNReal
namespace GaussianLearningKL
noncomputable section

theorem acceptance_det {n r : ℕ} (t : ℝ) (ht : 0 ≤ t) (Z : Matrix (Fin n) (Fin r) ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin r), Real.exp (-(t/4)*qnorm (Z*ᵥx.ofLp)) ∂stdGaussian _) =
      1 / Real.sqrt (1+(t/2) • (Zᵀ*Z)).det := by
  have hG : (Zᵀ*Z).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Z
  rw [← stdGaussian_quadratic_laplace _ (hG.smul (div_nonneg ht (by norm_num : (0:ℝ)≤2)))]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  rw [qnorm_eq_dot,Matrix.smul_mulVec,dotProduct_smul,← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
  simp [smul_eq_mul]
  ring

private theorem numeric_signal (ε D : ℝ) (hε : 0<ε) (hε' : ε < 0.005) (hD : 1+1000*ε/36 ≤ D) :
    2*ε < (1-1/Real.sqrt D)/2 := by
  have hpos : 0<D := by linarith
  have hs : 1+10*ε < Real.sqrt D := by
    apply (Real.lt_sqrt (by positivity)).mpr
    nlinarith [mul_pos hε (sub_pos.mpr hε')]
  have hk : 1/(Real.sqrt D) ≤ 1/(1+10*ε) := by gcongr
  have hd : 0<1+10*ε := by positivity
  calc 2*ε < (1-1/(1+10*ε))/2 := by
          rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2)]
          have hf : 1/(1+10*ε) < 1-4*ε := by
            rw [div_lt_iff₀ hd]
            nlinarith [mul_pos hε (sub_pos.mpr hε')]
          linarith
    _ ≤ _ := by linarith

/-- Grassmann-separated displacement subspaces give separated Fock states, even after
the common squeezing of arbitrarily large energy. -/
theorem squeezed_packing_separation {n : ℕ} (hn : 0<n) (ε : ℝ) (hε : 0<ε) (hε' : ε<0.005)
    (L κ : ℝ) (hL : 0<L) (hκ : κ^2 = (1000*ε/n)/(2*L))
    (U V : Matrix (Fin n) (Fin ⌈(n:ℝ)/9⌉₊) ℝ) (hU : Uᵀ*U=1) (hV : Vᵀ*V=1)
    (hc : ((Uᵀ*V)*(Uᵀ*V)ᵀ).trace ≤ (n:ℝ)/18)
    (ρ : State (Occupation (Fin n))) (ψ : Hilbert (Occupation (Fin n)))
    (h1 : ‖ψ‖=1) (hψ : ρ.coefficients=rankOne ψ) (hρ : IsGaussianState ρ 0 (baseCov n (L/2) (L⁻¹/2)))
    (σ τ : State (Occupation (Fin n)))
    (hσ : σ.coefficients = fun i j => ∫ x : EuclideanSpace ℝ (Fin ⌈(n:ℝ)/9⌉₊),
        rankOne (ketOrbit ψ (disp κ U x)) i j ∂stdGaussian _)
    (hτ : τ.coefficients = fun i j => ∫ x : EuclideanSpace ℝ (Fin ⌈(n:ℝ)/9⌉₊),
        rankOne (ketOrbit ψ (disp κ V x)) i j ∂stdGaussian _) :
    ENNReal.ofReal (2*ε) < traceDist σ.coefficients τ.coefficients := by
  let t := 1000*ε/(n:ℝ)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ht : 0 ≤ t := by dsimp [t]; positivity
  obtain ⟨W,hW,h⟩ := packing_test L t κ hL hκ U hU ρ ψ h1 hψ hρ
  have ha : testPair W σ.coefficients = 1 := by
    simpa [residual_self U hU,qnorm] using h U σ hσ
  let Z := residual U V
  let C := (t/2) • (Zᵀ*Z)
  have hb : testPair W τ.coefficients = ((1 / Real.sqrt (1+C).det : ℝ) : ℂ) := by
    simpa only [Z,C,acceptance_det t ht] using h V τ hτ
  have hG : (Zᵀ*Z).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Z
  have hC : C.PosSemidef := hG.smul (div_nonneg ht (by norm_num))
  have htrace : (n:ℝ)/18 ≤ (Zᵀ*Z).trace := by
    rw [show Zᵀ*Z = Vᵀ*(1-U*Uᵀ)*V from residual_gram U V hU,cap_orthogonal_trace U V hV]
    linarith [Nat.le_ceil ((n:ℝ)/9)]
  have hd : 1+1000*ε/36 ≤ (1+C).det := by
    refine le_trans ?_ (one_add_trace_le_det C hC)
    rw [show C.trace=(t/2)*(Zᵀ*Z).trace from Matrix.trace_smul ..]
    calc 1+1000*ε/36 = 1+(t/2)*((n:ℝ)/18) := by dsimp [t]; field_simp; ring
      _ ≤ _ := by gcongr
  have hsig := numeric_signal ε _ hε hε' hd
  have hnorm : (1-1/Real.sqrt (1+C).det)/2 ≤ ‖testPair W σ.coefficients-testPair W τ.coefficients‖/2 := by
    rw [ha,hb,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exact le_abs_self _
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ‖testPair W σ.coefficients-testPair W τ.coefficients‖/2)).mpr
    (hsig.trans_le hnorm) |>.trans_le (testPair_sub_le W hW _ _ σ.density.1 τ.density.1)

end
end GaussianLearningKL

end

section

open BosonicLearn MeasureTheory ProbabilityTheory InformationTheory GaussianLearningKL
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix ENNReal

private lemma countFamily :
    ∃ A : ℝ, 0 < A ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      100 ≤ n ∧ ∃ M : ℕ, 8 ≤ M ∧ A*(n:ℝ)^2 ≤ Real.log M ∧
        ∃ U : Fin M → Matrix (Fin n) (Fin ⌈(n:ℝ)/9⌉₊) ℝ,
          (∀ a, (U a)ᵀ * U a = 1) ∧
          ∀ a b, a ≠ b → (((U a)ᵀ * U b) * ((U a)ᵀ * U b)ᵀ).trace ≤ (n:ℝ)/18 := by
  obtain ⟨c, hc, hC⟩ := BosonicResources.lemma_C1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c*Real.log 2, by positivity, max 100 ⌈3/c⌉₊, ?_⟩
  intro n hn
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hnc : ⌈3/c⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnc' : 3/c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  have hnc3 := (div_le_iff₀ hc).mp hnc'
  have hcn : 3 ≤ c*(n:ℝ)^2 := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hc.le hn0) (sub_nonneg.mpr hnr)]
  obtain ⟨M, hM, U, hU, hO⟩ := hC n (by omega)
  have h8r : (8:ℝ) ≤ M := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hcn
    norm_num at h
    exact h.trans hM
  have hlogM := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _) hM
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at hlogM
  exact ⟨hn100, M, by exact_mod_cast h8r, by linarith, U, hU, hO⟩

theorem solution :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ ε : ℝ, 0 < ε → ε < 0.005 → ∀ E : ℝ, 1 < E →
      ∃ (M : ℕ) (ρ : Fin M → State (Occupation (Fin n)))
        (S : Fin M → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        8 ≤ M ∧ A * (n : ℝ) ^ 2 ≤ Real.log M ∧
        (∀ a, IsGaussianState (ρ a) 0 (S a) ∧
          (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S a).PosSemidef) ∧
        (∀ a b, a ≠ b → ENNReal.ofReal (2 * ε) <
          traceDist (ρ a).coefficients (ρ b).coefficients) ∧
        ∀ a b, klDiv
          (multivariateGaussian 0 (S a + (1 / 2 : ℝ) • 1))
          (multivariateGaussian 0 (S b + (1 / 2 : ℝ) • 1)) ≤
          ENNReal.ofReal (B * ε ^ 2 / (E ^ 2 * n)) := by
  obtain ⟨A,hA,n₀,hfam⟩ := countFamily
  refine ⟨A,125000,hA,by norm_num,n₀,?_⟩
  intro n hn ε hε hε' E hE
  obtain ⟨hn100,M,hM,hsize,U,hU,hO⟩ := hfam n hn
  let L := 2*E
  let t := 1000*ε/(n:ℝ)
  let κ := Real.sqrt (t/(2*L))
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn100
  have hnr : (0:ℝ)<n := by linarith
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL' : 0<L := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hκ : κ^2=t/(2*L) := Real.sq_sqrt (by positivity)
  have hcap : 1+t ≤ L^2 := by
    have hsmall : t ≤ 1 := (div_le_one hnr).mpr (by linarith)
    dsimp [L]
    nlinarith [sq_nonneg (E-1)]
  obtain ⟨base,ψ,h1,hψ,hbase⟩ := squeezed_pure_base n L hL
  choose σ hσ hcoef using fun a => squeezed_mixture L t κ hκ (U a) base ψ hψ hbase
  refine ⟨M,σ,fun a => squeezedCov L t (U a),hM,hsize,fun a => ⟨hσ a,?_⟩,?_,?_⟩
  · simpa [L] using squeezed_cap L t hL' ht hcap (U a) (hU a)
  · intro a b hne
    exact squeezed_packing_separation (by omega) ε hε hε' L κ hL' hκ (U a) (U b)
      (hU a) (hU b) (hO a b hne) base ψ h1 hψ hbase (σ a) (σ b) (hcoef a) (hcoef b)
  · intro a b
    refine (squeezed_packing_kl_le (by omega) E (1000*ε) (by linarith) (by positivity)
      (U a) (U b) (hU a) (hU b)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have he : 0<E := by linarith
    field_simp
    nlinarith

end
end HeterodynePhysicalPacking

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix
open BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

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

/-- Closed trace-distance balls around a state are Borel sets of the trace-norm topology. -/
private lemma measurableSet_traceBall {I : Type} (ρ : State I) (ε : ℝ) (hε : 0 ≤ ε) :
    MeasurableSet {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} := by
  have e : {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} =
      ⋂ k : ℕ, {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} := by
    ext σ
    rw [Set.mem_iInter]
    show traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε ↔
      ∀ k : ℕ, traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))
    unfold traceDist
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h2 : ENNReal.ofReal ε * 2 = ENNReal.ofReal (2 * ε) := by
      rw [mul_comm 2 ε, ENNReal.ofReal_mul hε]
      simp
    rw [h2]
    constructor
    · intro h k
      refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ by exact_mod_cast hδ)
      refine (h k).le.trans ?_
      have h3 : ENNReal.ofReal (2 * ε) + (δ : ℝ≥0∞) = ENNReal.ofReal (2 * ε + δ) := by
        rw [ENNReal.ofReal_add (by positivity) δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  have ho : IsOpen {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
      ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨ρ, 2 * ε + 1 / ((k : ℝ) + 1), by positivity, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ho


private theorem disjoint_traceBalls {I : Type} (ε : ℝ) (hε : 0 ≤ ε) (ρ τ : State I)
    (h : ENNReal.ofReal (2 * ε) < traceDist ρ.coefficients τ.coefficients) :
    Disjoint {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε}
      {σ : State I | traceDist σ.coefficients τ.coefficients ≤ ENNReal.ofReal ε} := by
  apply Set.disjoint_left.mpr
  intro σ hρ hτ
  apply h.not_ge
  calc
    traceDist ρ.coefficients τ.coefficients ≤
      traceDist ρ.coefficients σ.coefficients + traceDist σ.coefficients τ.coefficients :=
      traceDist_triangle _ _ _
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε :=
      add_le_add (by rw [traceDist_comm']; exact hρ) hτ
    _ = ENNReal.ofReal (2 * ε) := by rw [two_mul, ENNReal.ofReal_add hε hε]

/-- Freeze the POVMs at the default history. This preserves the transcript on a
state whenever all histories at a given round have the same Born law on it. -/
private theorem transcript_of_history_independent_laws {n N : ℕ} {O : Type}
    [MeasurableSpace O] [Inhabited O] (sch : AdaptiveScheme n N O)
    (ρ : State (Occupation (Fin n)))
    (h : ∀ (t : Fin N) (x y : Fin t → O),
      (sch.povm t x).law ρ.coefficients = (sch.povm t y).law ρ.coefficients) :
    transcriptLaw sch ρ.coefficients =
      Measure.pi (fun i => (sch.povm i (fun _ => default)).law ρ.coefficients) := by
  let frozen : AdaptiveScheme n N O := {
    povm := fun t _ => sch.povm t (fun _ => default)
    round := fun σ t => Kernel.const _ (sch.round σ t (fun _ => default))
    round_markov := by
      intro σ t
      let _ := sch.round_markov σ t
      infer_instance
    round_born := by
      intro σ hσ t x
      exact sch.round_born σ hσ t (fun _ => default) }
  have hr : sch.round ρ.coefficients = frozen.round ρ.coefficients := by
    funext t
    apply Kernel.ext
    intro x
    change sch.round ρ.coefficients t x = sch.round ρ.coefficients t (fun _ => default)
    simpa only [sch.round_born _ ρ.density] using h t x (fun _ => default)
  calc
    transcriptLaw sch ρ.coefficients = transcriptLaw frozen ρ.coefficients :=
      congrArg (fun κ => sequentialLaw κ N le_rfl) hr
    _ = _ := LogLogJam.Supplement.nonadaptive_transcript_product frozen ρ (fun _ _ _ => rfl)

private theorem fixedSeedTranscript {n N : ℕ}
    (sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hV : ∀ t x, IsGaussianMeasurement (sch.povm t x) V)
    (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hρ : IsGaussianState ρ μ S) :
    transcriptLaw sch ρ.coefficients =
      Measure.pi (fun _ : Fin N => multivariateGaussian (WithLp.toLp 2 μ) (S + V)) := by
  have hround (i : Fin N) (x : Fin i → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
    gaussian_measurement_law _ _ (hV i x) _ _ _ hρ
  rw [transcript_of_history_independent_laws sch ρ (fun t x y => (hround t x).trans (hround t y).symm)]
  simp_rw [hround]

private theorem sample_lower_of_kl {n N M : ℕ} {A B ε W : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hW : 0 < W)
    (hM : 8 ≤ M) (hn : 0 < n) (hsize : A * (n : ℝ)^2 ≤ Real.log M)
    (htest : ENNReal.ofReal ((2/3) * Real.log M - Real.log 2) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (B * ε^2 / (W * n))) :
    (A / (3 * B)) * (W * (n : ℝ)^3 / ε^2) ≤ N := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlogs : 3 * Real.log 2 ≤ Real.log M := by
    have h8 : (2 : ℝ)^3 ≤ M := by norm_num; exact_mod_cast hM
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by positivity : 0 < (2 : ℝ)^3) h8)
  have htest' : (2/3) * Real.log M - Real.log 2 ≤
      (N : ℝ) * (B * ε^2 / (W * n)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    simpa using htest
  have hl : A * (n : ℝ)^2 ≤ 3 * ((N : ℝ) * (B * ε^2 / (W * n))) := by
    linarith only [htest', hlogs, hsize]
  have hden : 0 < W * (n : ℝ) := mul_pos hW hnr
  have ha : A * (n : ℝ)^2 * (W * n) ≤ 3 * (N : ℝ) * (B * ε^2) := by
    apply (le_div_iff₀ hden).mp
    calc A * (n : ℝ)^2 ≤ _ := hl
         _ = _ := by ring
  calc
    (A / (3 * B)) * (W * (n : ℝ)^3 / ε^2) =
        (A * (n : ℝ)^2 * (W * n)) / (3 * B * ε^2) := by field_simp
    _ ≤ (N : ℝ) := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [ha])

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε < 0.005 → ∀ E : ℝ, 1 < E →
      ∀ (N : ℕ) (Sch : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (est : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (State (Occupation (Fin n)))),
        IsMarkovKernel est →
        (∀ (t : Fin N) (x : Fin t → EuclideanSpace ℝ (Fin n ⊕ Fin n)),
          IsGaussianMeasurement (Sch.povm t x)
            ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))) →
        (∀ (ρ : State (Occupation (Fin n))) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
          IsGaussianState ρ 0 S →
          (E • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
          ENNReal.ofReal (2 / 3) ≤ successProb Sch est ρ.coefficients ε) →
        c * (E ^ 2 * (n : ℝ) ^ 3 / ε ^ 2) ≤ N := by
  obtain ⟨A, B, hA, hB, n₀, hpack⟩ := HeterodynePhysicalPacking.solution
  refine ⟨A / (3 * B), by positivity, max n₀ 1, ?_⟩
  intro n hn ε hε hcut E hE N sch est hest hseed hsucc
  have hn' : n₀ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := (le_max_right n₀ 1).trans hn
  obtain ⟨M, ρ, S, hM, hsize, hparam, hsep, hkl⟩ := hpack n hn' ε hε hcut E hE
  let P (i : Fin M) := multivariateGaussian 0 (S i + (1 / 2 : ℝ) • 1)
  let balls (i : Fin M) := {σ : State (Occupation (Fin n)) |
    traceDist σ.coefficients (ρ i).coefficients ≤ ENNReal.ofReal ε}
  have hm : 0 < M := by omega
  let ref : Fin M := ⟨0, hm⟩
  let _ := hest
  have hmeas (i : Fin M) : MeasurableSet (balls i) := measurableSet_traceBall (ρ i) ε hε.le
  have hdis : Pairwise (fun i j => Disjoint (balls i) (balls j)) :=
    fun i j hij => disjoint_traceBalls ε hε.le (ρ i) (ρ j) (hsep i j hij)
  have hs (i : Fin M) : ENNReal.ofReal (2 / 3) ≤
      ((Measure.pi fun _ : Fin N => P i).bind est) (balls i) := by
    obtain ⟨hG, hS⟩ := hparam i
    rw [Measure.bind_apply (hmeas i) est.aemeasurable]
    have h := hsucc (ρ i) (S i) hG hS
    unfold successProb at h
    rw [fixedSeedTranscript sch _ hseed (ρ i) 0 (S i) hG] at h
    exact h
  have htest := StatisticalLearning.iid_packing_kl_converse hm N P (P ref) est balls hmeas hdis
    (2 / 3) (B * ε ^ 2 / (E ^ 2 * n)) (fun i => hkl i ref) hs
  exact sample_lower_of_kl hA hB hε (by positivity : 0 < E ^ 2) hM hnpos hsize htest
