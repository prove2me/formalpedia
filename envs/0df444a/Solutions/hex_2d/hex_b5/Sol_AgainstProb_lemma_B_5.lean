-- Prove2me | solution 1 for AgainstProb.lemma_B_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:50:47.726967+00:00
-- url     : https://prove2.me/submissions/c07bb17a-d68f-4d10-8712-f2062858e5a3

import Mathlib
import Definitions.hex_16.hex_f8.Def_AgainstProb_Haar

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open MeasureTheory

open AgainstProb

namespace B5Aux

open scoped ComplexOrder Matrix

instance secondCountable_Ud (d : ℕ) : SecondCountableTopology (Ud d) := by
  haveI : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

lemma haarU_map_mul_right (d : ℕ) (g : Ud d) : (haarU d).map (· * g) = haarU d := by
  have hmeas : Measurable (· * g : Ud d → Ud d) := (continuous_mul_const g).measurable
  set μ' := (haarU d).map (· * g) with hμ'
  haveI : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map _ _
  have : μ'.IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [hμ', Measure.map_map (continuous_const_mul h).measurable hmeas]
    have : ((h * ·) ∘ (· * g) : Ud d → Ud d) = (· * g) ∘ (h * ·) := by
      funext x; simp [mul_assoc]
    rw [this, ← Measure.map_map hmeas (continuous_const_mul h).measurable]
    rw [MeasureTheory.map_mul_left_eq_self]
  have h1 := Measure.haarMeasure_unique μ' ⊤
  have h2 : μ' (⊤ : TopologicalSpace.PositiveCompacts (Ud d)) = 1 := by
    rw [TopologicalSpace.PositiveCompacts.coe_top, hμ', Measure.map_apply hmeas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [h1, h2, one_smul]
  rfl

instance rightInv (d : ℕ) : (haarU d).IsMulRightInvariant := ⟨haarU_map_mul_right d⟩

/-- `φ(U) = U† ψ`. -/
noncomputable def phi {d : ℕ} (ψ : Fin d → ℂ) (U : Ud d) : Fin d → ℂ :=
  star (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ ψ

lemma phi_mul {d : ℕ} (ψ : Fin d → ℂ) (U V : Ud d) :
    phi ψ (U * V) = star (V : Matrix (Fin d) (Fin d) ℂ) *ᵥ phi ψ U := by
  simp only [phi, Submonoid.coe_mul, star_mul, Matrix.mulVec_mulVec]

lemma phi_cont {d : ℕ} (ψ : Fin d → ℂ) (k : Fin d) : Continuous fun U : Ud d => phi ψ U k := by
  unfold phi
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finset_sum _ fun j _ => ?_
  exact ((continuous_star.comp continuous_subtype_val).matrix_elem k j).mul continuous_const

/-- Invariance of the law of `φ` under `x ↦ V† x`. -/
lemma integral_inv {d : ℕ} (ψ : Fin d → ℂ) (F : (Fin d → ℂ) → ℝ) (V : Ud d) :
    ∫ U, F (phi ψ U) ∂(haarU d) =
      ∫ U, F (star (V : Matrix (Fin d) (Fin d) ℂ) *ᵥ phi ψ U) ∂(haarU d) := by
  rw [← integral_mul_right_eq_self (μ := haarU d) (fun U => F (phi ψ U)) V]
  simp only [phi_mul]

lemma integrable_of_cont {d : ℕ} (f : Ud d → ℝ) (hf : Continuous f) : Integrable f (haarU d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma phi_norm {d : ℕ} (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) (U : Ud d) :
    ∑ k, ‖phi ψ U k‖ ^ 2 = 1 := by
  have hU : (U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 U.2
  have h1 : ∀ x : Fin d → ℂ, (∑ k, ‖x k‖ ^ 2 : ℝ) = (star x ⬝ᵥ x).re := by
    intro x
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1, ← hψ, h1]
  congr 1
  unfold phi
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.star_eq_conjTranspose, star_star, hU, Matrix.vecMul_one]

/-! ### Special unitaries -/

/-- The permutation unitary. -/
noncomputable def permU {d : ℕ} (σ : Equiv.Perm (Fin d)) : Ud d :=
  ⟨Matrix.of fun i j => if σ i = j then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, if_true, star_one, one_mul]
    · intro k _ hk
      rw [if_neg (fun h => hk (by rw [← h, Equiv.symm_apply_apply])), star_zero, zero_mul]
    · simp⟩

lemma star_permU_mulVec {d : ℕ} (σ : Equiv.Perm (Fin d)) (x : Fin d → ℂ) :
    star ((permU σ : Ud d) : Matrix (Fin d) (Fin d) ℂ) *ᵥ x = x ∘ σ.symm := by
  funext i
  simp only [permU, Matrix.mulVec, dotProduct, Matrix.star_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro k _ hk
    rw [if_neg (fun h => hk (by rw [← h, Equiv.symm_apply_apply])), star_zero, zero_mul]
  · simp

/-- The phase unitary `diag(1, …, c, …, 1)`. -/
noncomputable def phaseU {d : ℕ} (k : Fin d) (c : ℂ) (hc : star c * c = 1) : Ud d :=
  ⟨Matrix.diagonal fun j => if j = k then c else 1, by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext j
    by_cases hj : j = k
    · simp only [hj, if_true, Pi.star_apply]; exact hc
    · simp [hj]⟩

lemma star_phaseU_mulVec {d : ℕ} (k : Fin d) (c : ℂ) (hc : star c * c = 1) (x : Fin d → ℂ) (j : Fin d) :
    (star ((phaseU k c hc : Ud d) : Matrix (Fin d) (Fin d) ℂ) *ᵥ x) j =
      (if j = k then star c else 1) * x j := by
  simp only [phaseU, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
  by_cases hj : j = k <;> simp [hj]

/-- `1/√2`. -/
noncomputable def sq2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

lemma sq2_sq : sq2 * sq2 = 1 / 2 := by
  unfold sq2
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  push_cast; ring

lemma star_sq2 : star sq2 = sq2 := by
  unfold sq2; rw [Complex.star_def, Complex.conj_ofReal]

lemma conj_sq2 : (starRingEnd ℂ) sq2 = sq2 := by
  unfold sq2; rw [Complex.conj_ofReal]

/-- The Hadamard block. -/
noncomputable def H2 : Matrix (Fin 2) (Fin 2) ℂ := !![sq2, sq2; sq2, -sq2]

lemma H2_unitary : star H2 * H2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, star_sq2, conj_sq2] <;>
    linear_combination (2 : ℂ) * sq2_sq

/-- The Hadamard unitary on the first two coordinates of `Fin (2 + e)`. -/
noncomputable def hadU (e : ℕ) : Ud (2 + e) :=
  ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks H2 0 0 (1 : Matrix (Fin e) (Fin e) ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.reindex_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have h := H2_unitary
    rw [Matrix.star_eq_conjTranspose] at h
    simp [h, Matrix.fromBlocks_one]⟩

lemma star_hadU_mulVec (e : ℕ) (x : Fin (2 + e) → ℂ) :
    (star ((hadU e : Ud (2 + e)) : Matrix (Fin (2 + e)) (Fin (2 + e)) ℂ) *ᵥ x)
        (finSumFinEquiv (Sum.inl 0)) =
      sq2 * (x (finSumFinEquiv (Sum.inl 0)) + x (finSumFinEquiv (Sum.inl 1))) := by
  simp only [hadU, Matrix.mulVec, dotProduct, Matrix.star_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [Fin.sum_univ_two, H2, star_sq2, conj_sq2]
  ring

/-! ### Moments -/

lemma phi_cont' {d : ℕ} (ψ : Fin d → ℂ) : Continuous fun U : Ud d => phi ψ U :=
  continuous_pi fun k => phi_cont ψ k

lemma intF {d : ℕ} (ψ : Fin d → ℂ) (F : (Fin d → ℂ) → ℝ) (hF : Continuous F) :
    Integrable (fun U => F (phi ψ U)) (haarU d) :=
  integrable_of_cont _ (hF.comp (phi_cont' ψ))

lemma perm_inv {d : ℕ} (ψ : Fin d → ℂ) (F : (Fin d → ℂ) → ℝ) (σ : Equiv.Perm (Fin d)) :
    ∫ U, F (phi ψ U) ∂(haarU d) = ∫ U, F (phi ψ U ∘ σ.symm) ∂(haarU d) := by
  rw [integral_inv ψ F (permU σ)]
  simp only [star_permU_mulVec]

lemma m2_const {d : ℕ} (ψ : Fin d → ℂ) (k l : Fin d) :
    ∫ U, ‖phi ψ U k‖ ^ 2 ∂(haarU d) = ∫ U, ‖phi ψ U l‖ ^ 2 ∂(haarU d) := by
  rw [perm_inv ψ (fun x => ‖x k‖ ^ 2) (Equiv.swap k l)]
  simp [Equiv.symm_swap, Equiv.swap_apply_left]

lemma m4_diag {d : ℕ} (ψ : Fin d → ℂ) (k l : Fin d) :
    ∫ U, ‖phi ψ U k‖ ^ 2 * ‖phi ψ U k‖ ^ 2 ∂(haarU d) =
      ∫ U, ‖phi ψ U l‖ ^ 2 * ‖phi ψ U l‖ ^ 2 ∂(haarU d) := by
  rw [perm_inv ψ (fun x => ‖x k‖ ^ 2 * ‖x k‖ ^ 2) (Equiv.swap k l)]
  simp [Equiv.symm_swap, Equiv.swap_apply_left]

lemma m4_off {d : ℕ} (ψ : Fin d → ℂ) (k l k' l' : Fin d) (hkl : k ≠ l) (hkl' : k' ≠ l') :
    ∫ U, ‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2 ∂(haarU d) =
      ∫ U, ‖phi ψ U k'‖ ^ 2 * ‖phi ψ U l'‖ ^ 2 ∂(haarU d) := by
  -- a permutation with `σ⁻¹ k = k'`, `σ⁻¹ l = l'`
  set τ₁ := Equiv.swap k k' with hτ₁
  set l'' := τ₁ l with hl''
  set τ₂ := Equiv.swap l'' l' with hτ₂
  set σ := (τ₁.trans τ₂).symm with hσ
  have hk : σ.symm k = k' := by
    rw [hσ, Equiv.symm_symm, Equiv.trans_apply, hτ₁, Equiv.swap_apply_left, hτ₂]
    apply Equiv.swap_apply_of_ne_of_ne
    · rw [hl'', hτ₁]
      intro h
      have h2 : (Equiv.swap k k') l = (Equiv.swap k k') k := by
        rw [Equiv.swap_apply_left]; exact h.symm
      exact hkl ((Equiv.swap k k').injective h2).symm
    · exact hkl'
  have hl : σ.symm l = l' := by
    rw [hσ, Equiv.symm_symm, Equiv.trans_apply, ← hl'', hτ₂, Equiv.swap_apply_left]
  rw [perm_inv ψ (fun x => ‖x k‖ ^ 2 * ‖x l‖ ^ 2) σ]
  simp only [Function.comp_apply, hk, hl]

lemma sum_m2 {d : ℕ} (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    ∑ k, ∫ U, ‖phi ψ U k‖ ^ 2 ∂(haarU d) = 1 := by
  rw [← integral_finsetSum _ (fun k _ => intF ψ (fun x => ‖x k‖ ^ 2) (by fun_prop))]
  simp only [phi_norm ψ hψ, integral_const, smul_eq_mul, mul_one]
  simp [Measure.real]

lemma sum_m4 {d : ℕ} (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    ∑ k, ∑ l, ∫ U, ‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2 ∂(haarU d) = 1 := by
  have h : ∀ k, ∑ l, ∫ U, ‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2 ∂(haarU d) =
      ∫ U, ∑ l, ‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2 ∂(haarU d) := fun k =>
    (integral_finsetSum _ (fun l _ => intF ψ (fun x => ‖x k‖ ^ 2 * ‖x l‖ ^ 2) (by fun_prop))).symm
  simp only [h]
  rw [← integral_finsetSum _ (fun k _ => intF ψ (fun x => ∑ l, ‖x k‖ ^ 2 * ‖x l‖ ^ 2) (by fun_prop))]
  have h2 : ∀ U : Ud d, ∑ k, ∑ l, ‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2 = 1 := by
    intro U
    rw [← Finset.sum_mul_sum, phi_norm ψ hψ, one_mul]
  simp only [h2, integral_const, smul_eq_mul, mul_one]
  simp [Measure.real]

lemma norm_sq2_mul (u : ℂ) : ‖sq2 * u‖ ^ 2 = ‖u‖ ^ 2 / 2 := by
  have h : ‖sq2‖ ^ 2 = 1 / 2 := by
    have : ‖sq2‖ ^ 2 = (sq2 * star sq2).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [this, star_sq2, sq2_sq]; norm_num
  rw [norm_mul, mul_pow, h]; ring

lemma normsq_add (z w : ℂ) : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (z * star w).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add, Complex.star_def]

lemma re_sq_gen (u : ℂ) : u.re ^ 2 = (‖u‖ ^ 2 + (u ^ 2).re) / 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq u, Complex.mul_re]
  ring

lemma re_sq_eq (z w : ℂ) : (z * star w).re ^ 2 = (‖z‖ ^ 2 * ‖w‖ ^ 2 + ((z * star w) ^ 2).re) / 2 := by
  have h1 : ‖z‖ ^ 2 * ‖w‖ ^ 2 = ‖z * star w‖ ^ 2 := by
    rw [norm_mul, norm_star, mul_pow]
  rw [h1, re_sq_gen]

lemma a_eq_2b (e : ℕ) (ψ : Fin (2 + e) → ℂ) :
    ∫ U, ‖phi ψ U (finSumFinEquiv (Sum.inl 0))‖ ^ 2 * ‖phi ψ U (finSumFinEquiv (Sum.inl 0))‖ ^ 2
        ∂(haarU (2 + e)) =
      2 * ∫ U, ‖phi ψ U (finSumFinEquiv (Sum.inl 0))‖ ^ 2 * ‖phi ψ U (finSumFinEquiv (Sum.inl 1))‖ ^ 2
        ∂(haarU (2 + e)) := by
  set i0 : Fin (2 + e) := finSumFinEquiv (Sum.inl 0) with hi0
  set i1 : Fin (2 + e) := finSumFinEquiv (Sum.inl 1) with hi1
  have h01 : i1 ≠ i0 := by
    rw [hi0, hi1]; intro h; have := finSumFinEquiv.injective h; simp at this
  set μ := haarU (2 + e) with hμ
  -- the Hadamard step
  have hH : ∫ U, ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i0‖ ^ 2 ∂μ =
      ∫ U, ((‖phi ψ U i0‖ ^ 2 + ‖phi ψ U i1‖ ^ 2 + 2 * (phi ψ U i0 * star (phi ψ U i1)).re) / 2) ^ 2 ∂μ := by
    rw [integral_inv ψ (fun x => ‖x i0‖ ^ 2 * ‖x i0‖ ^ 2) (hadU e)]
    congr 1; funext U
    rw [hi0, star_hadU_mulVec, ← hi0, ← hi1, norm_sq2_mul, normsq_add]
    ring
  -- the sign step
  have hS : ∫ U, (‖phi ψ U i0‖ ^ 2 + ‖phi ψ U i1‖ ^ 2) * (phi ψ U i0 * star (phi ψ U i1)).re ∂μ = 0 := by
    have hc : star (-1 : ℂ) * (-1) = 1 := by simp
    set F : (Fin (2 + e) → ℂ) → ℝ := fun x => (‖x i0‖ ^ 2 + ‖x i1‖ ^ 2) * (x i0 * star (x i1)).re
      with hF
    have h := integral_inv ψ F (phaseU i0 (-1) hc)
    have key : ∀ U : Ud (2 + e),
        F (star ((phaseU i0 (-1) hc : Ud (2 + e)) : Matrix (Fin (2 + e)) (Fin (2 + e)) ℂ) *ᵥ phi ψ U) =
          -(F (phi ψ U)) := by
      intro U
      rw [hF]
      simp only []
      rw [star_phaseU_mulVec, star_phaseU_mulVec, if_pos rfl, if_neg h01, one_mul]
      simp; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_neg] at h
    show ∫ U, F (phi ψ U) ∂μ = 0
    linarith
  -- the phase step
  have hQ : ∫ U, ((phi ψ U i0 * star (phi ψ U i1)) ^ 2).re ∂μ = 0 := by
    have hc : star Complex.I * Complex.I = 1 := by simp
    set F : (Fin (2 + e) → ℂ) → ℝ := fun x => ((x i0 * star (x i1)) ^ 2).re with hF
    have h := integral_inv ψ F (phaseU i0 Complex.I hc)
    have key : ∀ U : Ud (2 + e),
        F (star ((phaseU i0 Complex.I hc : Ud (2 + e)) : Matrix (Fin (2 + e)) (Fin (2 + e)) ℂ) *ᵥ
          phi ψ U) = -(F (phi ψ U)) := by
      intro U
      rw [hF]
      simp only []
      rw [star_phaseU_mulVec, star_phaseU_mulVec, if_pos rfl, if_neg h01, one_mul]
      have : (star Complex.I * phi ψ U i0 * star (phi ψ U i1)) ^ 2 =
          (star Complex.I) ^ 2 * (phi ψ U i0 * star (phi ψ U i1)) ^ 2 := by ring
      rw [this]
      have hI : (star Complex.I) ^ 2 = -1 := by
        rw [Complex.star_def, Complex.conj_I]; ring_nf; simp
      rw [hI]; simp
    rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_neg] at h
    show ∫ U, F (phi ψ U) ∂μ = 0
    linarith
  -- combine
  have hpt : ∀ U : Ud (2 + e),
      ((‖phi ψ U i0‖ ^ 2 + ‖phi ψ U i1‖ ^ 2 + 2 * (phi ψ U i0 * star (phi ψ U i1)).re) / 2) ^ 2 =
        ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i0‖ ^ 2 / 4 + ‖phi ψ U i1‖ ^ 2 * ‖phi ψ U i1‖ ^ 2 / 4 +
          ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i1‖ ^ 2 +
          (‖phi ψ U i0‖ ^ 2 + ‖phi ψ U i1‖ ^ 2) * (phi ψ U i0 * star (phi ψ U i1)).re +
          ((phi ψ U i0 * star (phi ψ U i1)) ^ 2).re / 2 := by
    intro U
    have h := re_sq_eq (phi ψ U i0) (phi ψ U i1)
    have e1 : ((‖phi ψ U i0‖ ^ 2 + ‖phi ψ U i1‖ ^ 2 + 2 * (phi ψ U i0 * star (phi ψ U i1)).re) / 2) ^ 2 =
        (‖phi ψ U i0‖ ^ 2 + ‖phi ψ U i1‖ ^ 2) ^ 2 / 4 +
          (‖phi ψ U i0‖ ^ 2 + ‖phi ψ U i1‖ ^ 2) * (phi ψ U i0 * star (phi ψ U i1)).re +
          (phi ψ U i0 * star (phi ψ U i1)).re ^ 2 := by ring
    rw [e1, h]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hH
  have j1 := intF ψ (fun x => ‖x i0‖ ^ 2 * ‖x i0‖ ^ 2 / 4) (by fun_prop)
  have j2 := intF ψ (fun x => ‖x i1‖ ^ 2 * ‖x i1‖ ^ 2 / 4) (by fun_prop)
  have j3 := intF ψ (fun x => ‖x i0‖ ^ 2 * ‖x i1‖ ^ 2) (by fun_prop)
  have j4 := intF ψ (fun x => (‖x i0‖ ^ 2 + ‖x i1‖ ^ 2) * (x i0 * star (x i1)).re) (by fun_prop)
  have j5 := intF ψ (fun x => ((x i0 * star (x i1)) ^ 2).re / 2) (by fun_prop)
  have j12 : Integrable (fun U => ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i0‖ ^ 2 / 4 +
      ‖phi ψ U i1‖ ^ 2 * ‖phi ψ U i1‖ ^ 2 / 4) μ := j1.add j2
  have j123 : Integrable (fun U => ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i0‖ ^ 2 / 4 +
      ‖phi ψ U i1‖ ^ 2 * ‖phi ψ U i1‖ ^ 2 / 4 + ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i1‖ ^ 2) μ := j12.add j3
  have j1234 : Integrable (fun U => ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i0‖ ^ 2 / 4 +
      ‖phi ψ U i1‖ ^ 2 * ‖phi ψ U i1‖ ^ 2 / 4 + ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i1‖ ^ 2 +
      (‖phi ψ U i0‖ ^ 2 + ‖phi ψ U i1‖ ^ 2) * (phi ψ U i0 * star (phi ψ U i1)).re) μ := j123.add j4
  rw [integral_add j1234 j5, integral_add j123 j4, integral_add j12 j3, integral_add j1 j2,
    integral_div, integral_div, integral_div, hS, hQ, m4_diag ψ i1 i0] at hH
  linarith

lemma moments (d : ℕ) (hd : 2 ≤ d) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    (∀ k l, ∫ U, ‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2 ∂(haarU d) =
        if k = l then 2 / ((d : ℝ) * (d + 1)) else 1 / ((d : ℝ) * (d + 1))) ∧
      ∀ k, ∫ U, ‖phi ψ U k‖ ^ 2 ∂(haarU d) = 1 / (d : ℝ) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = 2 + e := ⟨d - 2, by omega⟩
  set i0 : Fin (2 + e) := finSumFinEquiv (Sum.inl 0) with hi0
  set i1 : Fin (2 + e) := finSumFinEquiv (Sum.inl 1) with hi1
  have h01 : i0 ≠ i1 := by
    rw [hi0, hi1]; intro h; have := finSumFinEquiv.injective h; simp at this
  set A := ∫ U, ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i0‖ ^ 2 ∂(haarU (2 + e)) with hA
  set B := ∫ U, ‖phi ψ U i0‖ ^ 2 * ‖phi ψ U i1‖ ^ 2 ∂(haarU (2 + e)) with hB
  have hAB : A = 2 * B := a_eq_2b e ψ
  have hm4 : ∀ k l, ∫ U, ‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2 ∂(haarU (2 + e)) = if k = l then A else B := by
    intro k l
    by_cases hkl : k = l
    · subst hkl; rw [if_pos rfl, hA]; exact m4_diag ψ k i0
    · rw [if_neg hkl, hB]; exact m4_off ψ k l i0 i1 hkl h01
  have hsum := sum_m4 ψ hψ
  simp only [hm4] at hsum
  have hrow : ∀ k : Fin (2 + e), ∑ l, (if k = l then A else B) = ((2 + e : ℕ) : ℝ) * B + (A - B) := by
    intro k
    have : ∀ l, (if k = l then A else B) = B + (if k = l then A - B else 0) := by
      intro l; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hdpos : (0 : ℝ) < ((2 + e : ℕ) : ℝ) := by positivity
  have hBval : B = 1 / (((2 + e : ℕ) : ℝ) * (((2 + e : ℕ) : ℝ) + 1)) := by
    rw [hAB] at hsum
    field_simp
    nlinarith
  refine ⟨fun k l => ?_, fun k => ?_⟩
  · rw [hm4]
    split_ifs
    · rw [hAB, hBval]; ring
    · exact hBval
  · have h2 := sum_m2 ψ hψ
    simp only [fun k' => m2_const ψ k' k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
    field_simp
    linarith

lemma second_moment (d : ℕ) (hd : 2 ≤ d) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) (lam : Fin d → ℝ)
    (hl1 : ∑ k, lam k = 1) :
    ∫ U, (∑ k, lam k * ‖phi ψ U k‖ ^ 2 - 1 / (d : ℝ)) ^ 2 ∂(haarU d) =
      (1 + ∑ k, lam k ^ 2) / ((d : ℝ) * (d + 1)) - 1 / (d : ℝ) ^ 2 := by
  obtain ⟨hm4, hm2⟩ := moments d hd ψ hψ
  set c : ℝ := 1 / (d : ℝ) with hc
  have hpt : ∀ U : Ud d, (∑ k, lam k * ‖phi ψ U k‖ ^ 2 - c) ^ 2 =
      (∑ k, ∑ l, (lam k * lam l) * (‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2) -
        2 * c * ∑ k, lam k * ‖phi ψ U k‖ ^ 2) + c ^ 2 := by
    intro U
    rw [sub_sq, sq, Finset.sum_mul_sum]
    have : ∀ k l, lam k * ‖phi ψ U k‖ ^ 2 * (lam l * ‖phi ψ U l‖ ^ 2) =
        (lam k * lam l) * (‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2) := fun k l => by ring
    simp only [this]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have jA : ∀ k l, Integrable (fun U => (lam k * lam l) * (‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2)) (haarU d) :=
    fun k l => intF ψ (fun x => (lam k * lam l) * (‖x k‖ ^ 2 * ‖x l‖ ^ 2)) (by fun_prop)
  have jB : ∀ k, Integrable (fun U => lam k * ‖phi ψ U k‖ ^ 2) (haarU d) :=
    fun k => intF ψ (fun x => lam k * ‖x k‖ ^ 2) (by fun_prop)
  have jA' : ∀ k, Integrable (fun U => ∑ l, (lam k * lam l) * (‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2))
      (haarU d) := fun k => integrable_finset_sum _ (fun l _ => jA k l)
  have jAA : Integrable (fun U => ∑ k, ∑ l, (lam k * lam l) * (‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2))
      (haarU d) := integrable_finset_sum _ (fun k _ => jA' k)
  have jBB : Integrable (fun U => 2 * c * ∑ k, lam k * ‖phi ψ U k‖ ^ 2) (haarU d) :=
    (integrable_finset_sum _ (fun k _ => jB k)).const_mul _
  have jAB : Integrable (fun U => ∑ k, ∑ l, (lam k * lam l) * (‖phi ψ U k‖ ^ 2 * ‖phi ψ U l‖ ^ 2) -
      2 * c * ∑ k, lam k * ‖phi ψ U k‖ ^ 2) (haarU d) := jAA.sub jBB
  rw [integral_add jAB (integrable_const _), integral_sub jAA jBB, integral_const,
    integral_finsetSum _ (fun k _ => jA' k)]
  have hinner : ∀ i, ∫ U, ∑ l, (lam i * lam l) * (‖phi ψ U i‖ ^ 2 * ‖phi ψ U l‖ ^ 2) ∂(haarU d) =
      ∑ l, (lam i * lam l) * ∫ U, ‖phi ψ U i‖ ^ 2 * ‖phi ψ U l‖ ^ 2 ∂(haarU d) := by
    intro i
    rw [integral_finsetSum _ (fun l _ => jA i l)]
    simp only [integral_const_mul]
  have hlin : ∫ U, 2 * c * ∑ k, lam k * ‖phi ψ U k‖ ^ 2 ∂(haarU d) =
      2 * c * ∑ k, lam k * ∫ U, ‖phi ψ U k‖ ^ 2 ∂(haarU d) := by
    rw [integral_const_mul, integral_finsetSum _ (fun k _ => jB k)]
    simp only [integral_const_mul]
  rw [Finset.sum_congr rfl (fun i _ => hinner i), hlin]
  simp only [hm4, hm2]
  simp only [smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set B' : ℝ := 1 / ((d : ℝ) * (d + 1)) with hB'
  have h2B : 2 / ((d : ℝ) * (d + 1)) = 2 * B' := by rw [hB']; ring
  rw [h2B]
  have e1 : ∑ k, ∑ l, lam k * lam l * (if k = l then 2 * B' else B') =
      B' * ((∑ k, lam k) * (∑ l, lam l)) + B' * ∑ k, lam k ^ 2 := by
    have : ∀ k l, lam k * lam l * (if k = l then 2 * B' else B') =
        B' * (lam k * lam l) + (if k = l then B' * lam k ^ 2 else 0) := by
      intro k l; split_ifs with h
      · subst h; ring
      · ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun k _ => ?_); rw [Finset.mul_sum]
  rw [e1, ← Finset.sum_mul, hl1, hc, hB']
  field_simp
  ring

lemma quad_eigen {d : ℕ} (φ : Fin d → ℂ) (W : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ) :
    star φ ⬝ᵥ (W * Matrix.diagonal (fun i => (lam i : ℂ)) * star W) *ᵥ φ =
      ((∑ k, lam k * ‖(star W *ᵥ φ) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h1 : star φ ᵥ* W = star (star W *ᵥ φ) := by
    rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma sq_integral_le {d : ℕ} (f : Ud d → ℝ) (hf : Continuous f) :
    (∫ U, f U ∂(haarU d)) ^ 2 ≤ ∫ U, f U ^ 2 ∂(haarU d) := by
  set m := ∫ U, f U ∂(haarU d) with hm
  have h0 : 0 ≤ ∫ U, (f U - m) ^ 2 ∂(haarU d) := integral_nonneg (fun U => sq_nonneg _)
  have hpt : ∀ U, (f U - m) ^ 2 = f U ^ 2 - 2 * m * f U + m ^ 2 := fun U => by ring
  have j1 : Integrable (fun U => f U ^ 2) (haarU d) := integrable_of_cont _ (hf.pow 2)
  have j2 : Integrable (fun U => 2 * m * f U) (haarU d) := (integrable_of_cont _ hf).const_mul _
  have j12 : Integrable (fun U => f U ^ 2 - 2 * m * f U) (haarU d) := j1.sub j2
  simp only [hpt] at h0
  rw [integral_add j12 (integrable_const _), integral_sub j1 j2, integral_const_mul, integral_const,
    ← hm] at h0
  simp only [smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h0
  nlinarith

lemma lamMax_bdd {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    BddAbove (Set.range fun x : {x : Fin d → ℂ // IsUnitVec x} => (star x.1 ⬝ᵥ ρ *ᵥ x.1).re) := by
  refine ⟨∑ i, ∑ j, ‖ρ i j‖, ?_⟩
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have hxi : ∀ i, ‖x i‖ ≤ 1 := by
    intro i
    have h1 : ‖x i‖ ^ 2 ≤ 1 := by
      rw [← hx]
      exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (x i)]
  calc (star x ⬝ᵥ ρ *ᵥ x).re ≤ ‖star x ⬝ᵥ ρ *ᵥ x‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖star x i * (ρ *ᵥ x) i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖ρ i j‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
        calc ‖x i‖ * ‖(ρ *ᵥ x) i‖ ≤ 1 * ‖(ρ *ᵥ x) i‖ :=
              mul_le_mul_of_nonneg_right (hxi i) (norm_nonneg _)
          _ = ‖∑ j, ρ i j * x j‖ := by rw [one_mul]; rfl
          _ ≤ ∑ j, ‖ρ i j * x j‖ := norm_sum_le _ _
          _ ≤ ∑ j, ‖ρ i j‖ := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              rw [norm_mul]
              calc ‖ρ i j‖ * ‖x j‖ ≤ ‖ρ i j‖ * 1 := mul_le_mul_of_nonneg_left (hxi j) (norm_nonneg _)
                _ = ‖ρ i j‖ := mul_one _

lemma eig_le_lamMax {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (W : Matrix (Fin d) (Fin d) ℂ)
    (hW1 : star W * W = 1) (lam : Fin d → ℝ)
    (hspec : ρ = W * Matrix.diagonal (fun i => (lam i : ℂ)) * star W) (k : Fin d) :
    lam k ≤ lamMax ρ := by
  set v : Fin d → ℂ := fun i => W i k with hv
  have hWv : star W *ᵥ v = Pi.single k 1 := by
    funext j
    have := congrFun (congrFun hW1 j) k
    rw [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, hv]
    rw [this, Matrix.one_apply, Pi.single_apply]
  have hunit : IsUnitVec v := by
    unfold IsUnitVec
    have := congrFun (congrFun hW1 k) k
    rw [Matrix.mul_apply, Matrix.one_apply, if_pos rfl] at this
    have h2 : ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = ∑ i, star W k i * W i k := by
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.star_apply, hv, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [this] at h2
    exact_mod_cast h2
  have hq : (star v ⬝ᵥ ρ *ᵥ v).re = lam k := by
    rw [hspec, quad_eigen, hWv, Complex.ofReal_re]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  rw [← hq]
  exact le_ciSup (lamMax_bdd ρ) ⟨v, hunit⟩

end B5Aux

open B5Aux
open scoped Matrix

theorem solution (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    MeasureTheory.Integrable (Dfun ρ ψ) (haarU d) ∧
      ∫ U, Dfun ρ ψ U ∂(haarU d) ≤ (2 : ℝ) ^ (-Real.logb 2 d - Hmin ρ / 2) := by
  obtain ⟨hPSD, htr⟩ := hρ
  have hH := hPSD.1
  set Wu := hH.eigenvectorUnitary with hWu
  set W := (Wu : Matrix (Fin d) (Fin d) ℂ) with hW
  have hW1 : star W * W = 1 := Unitary.coe_star_mul_self _
  set lam := hH.eigenvalues with hlam
  have hspec : ρ = W * Matrix.diagonal (fun i => (lam i : ℂ)) * star W := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hPSD.eigenvalues_nonneg i
  have hl1 : ∑ i, lam i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum] at h'
    rw [h']
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hlam]
  have hd1 : 1 ≤ d := by
    by_contra hd
    have : d = 0 := by omega
    subst this
    simp at hl1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- the function `D` in the eigenbasis
  have hrep : ∀ U : Ud d, Dfun ρ ψ U =
      |∑ k, lam k * ‖(star W *ᵥ phi ψ U) k‖ ^ 2 - 1 / (d : ℝ)| := by
    intro U
    unfold Dfun
    have h1 : star ψ ⬝ᵥ ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * star (U : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ =
        star (phi ψ U) ⬝ᵥ ρ *ᵥ phi ψ U := by
      unfold phi
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
    rw [h1, hspec, quad_eigen]
    rw [show ((d : ℂ))⁻¹ = (((1 / (d : ℝ)) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  set G : (Fin d → ℂ) → ℝ := fun x => |∑ k, lam k * ‖x k‖ ^ 2 - 1 / (d : ℝ)| with hG
  have hGc : Continuous G := by rw [hG]; fun_prop
  have hDc : Continuous (Dfun ρ ψ) := by
    have : Dfun ρ ψ = fun U => G (star W *ᵥ phi ψ U) := funext hrep
    rw [this]
    exact hGc.comp (Continuous.matrix_mulVec continuous_const (phi_cont' ψ))
  refine ⟨integrable_of_cont _ hDc, ?_⟩
  have hinv : ∫ U, Dfun ρ ψ U ∂(haarU d) = ∫ U, G (phi ψ U) ∂(haarU d) := by
    rw [integral_inv ψ G Wu]
    exact integral_congr_ae (Filter.Eventually.of_forall hrep)
  set f : Ud d → ℝ := fun U => ∑ k, lam k * ‖phi ψ U k‖ ^ 2 - 1 / (d : ℝ) with hf
  have hfc : Continuous f := by
    rw [hf]
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul ((phi_cont ψ k).norm.pow 2))
      |>.sub continuous_const
  have hGf : ∀ U, G (phi ψ U) = |f U| := fun U => rfl
  -- Cauchy–Schwarz
  have hCS : ∫ U, |f U| ∂(haarU d) ≤ Real.sqrt (∫ U, f U ^ 2 ∂(haarU d)) := by
    apply Real.le_sqrt_of_sq_le
    have := sq_integral_le (fun U => |f U|) hfc.abs
    simp only [sq_abs] at this
    exact this
  -- second moment bound
  set s := ∑ k, lam k ^ 2 with hs
  have hsec : ∫ U, f U ^ 2 ∂(haarU d) ≤ s / (d : ℝ) ^ 2 := by
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have hd : d = 1 := by omega
      subst hd
      have hz : ∀ U : Ud 1, f U = 0 := by
        intro U
        have hn := phi_norm ψ hψ U
        simp only [Fin.sum_univ_one] at hn hl1
        simp only [hf, Fin.sum_univ_one, hn, hl1]
        norm_num
      simp only [hz]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
    · rw [hf, second_moment d hd2 ψ hψ lam hl1]
      have hs0 : 0 ≤ s := Finset.sum_nonneg (fun k _ => sq_nonneg _)
      have h1 : (1 + s) / ((d : ℝ) * (d + 1)) ≤ (1 + s) / (d : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have h2 : (1 + s) / (d : ℝ) ^ 2 - 1 / (d : ℝ) ^ 2 = s / (d : ℝ) ^ 2 := by ring
      linarith
  -- `Σ λ² ≤ λ_max`
  have hsle : s ≤ lamMax ρ := by
    calc s = ∑ k, lam k * lam k := by rw [hs]; exact Finset.sum_congr rfl (fun k _ => sq (lam k))
      _ ≤ ∑ k, lam k * lamMax ρ := Finset.sum_le_sum (fun k _ =>
          mul_le_mul_of_nonneg_left (eig_le_lamMax ρ W hW1 lam hspec k) (hl0 k))
      _ = lamMax ρ := by rw [← Finset.sum_mul, hl1, one_mul]
  have hLpos : 0 < lamMax ρ := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < lam k := by
      by_contra hcon
      push_neg at hcon
      have : ∑ i, lam i ≤ 0 := Finset.sum_nonpos (fun i _ => hcon i)
      linarith
    exact lt_of_lt_of_le hk (eig_le_lamMax ρ W hW1 lam hspec k)
  -- the right-hand side
  have hRHS : (2 : ℝ) ^ (-Real.logb 2 d - Hmin ρ / 2) = Real.sqrt (lamMax ρ) / d := by
    unfold Hmin
    rw [show -Real.logb 2 d - -Real.logb 2 (lamMax ρ) / 2 =
      -Real.logb 2 d + Real.logb 2 (lamMax ρ) * (1 / 2) by ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num)
      (by norm_num) hdpos, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hLpos,
      Real.sqrt_eq_rpow]
    field_simp
  rw [hinv, hRHS]
  simp only [hGf]
  calc ∫ U, |f U| ∂(haarU d) ≤ Real.sqrt (∫ U, f U ^ 2 ∂(haarU d)) := hCS
    _ ≤ Real.sqrt (lamMax ρ / (d : ℝ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc ∫ U, f U ^ 2 ∂(haarU d) ≤ s / (d : ℝ) ^ 2 := hsec
          _ ≤ lamMax ρ / (d : ℝ) ^ 2 := by gcongr
    _ = Real.sqrt (lamMax ρ) / d := by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hdpos.le]
