-- Prove2me | solution 1 for NeutronDiffQ.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:37.964054+00:00
-- url     : https://prove2.me/submissions/597c4f52-e7b2-4c5d-a168-88571279aac9

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open MeasureTheory NeutronDiffQ

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution (a : Fin 3 → ℝ) (h : ℝ) (hh : 0 < h) :
    eigMin (elemMass a h) = h ^ 3 / 216 ∧ eigMax (elemMass a h) = 27 * (h ^ 3 / 216) ∧
    condNum (elemMass a h) = 27 := by
  have one_d : ∀ (a h : ℝ), 0 < h → ∀ s s' : Fin 2,
      ∫ t in Set.Icc a (a + h), localHat a h s t * localHat a h s' t =
        if s = s' then h / 3 else h / 6 := by
    intro a h hh s s'
    have P : ∀ c0 c1 c2 : ℝ, ∫ x in (0:ℝ)..h, (c0 + c1 * x + c2 * x ^ 2) =
        c0 * h + c1 * h ^ 2 / 2 + c2 * h ^ 3 / 3 := by
      intro c0 c1 c2
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
      · simp [integral_pow]; rw [intervalIntegral.integral_const_mul, integral_id]; ring
      all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have := intervalIntegral.integral_comp_add_right
      (fun t => localHat a h s t * localHat a h s' t) (a := 0) (b := h) a
    rw [zero_add, add_comm h a] at this
    rw [← this]
    have hh' : h ≠ 0 := hh.ne'
    fin_cases s <;> fin_cases s' <;> simp only [localHat] <;> simp
    · rw [intervalIntegral.integral_congr (g := fun x => 1 + (-2 / h) * x + (1 / h ^ 2) * x ^ 2)
        (fun x _ => by simp only; field_simp; ring), P]; field_simp; ring
    · rw [intervalIntegral.integral_congr (g := fun x => 0 + (1 / h) * x + (-1 / h ^ 2) * x ^ 2)
        (fun x _ => by simp only; field_simp; ring), P]; field_simp; ring
    · rw [intervalIntegral.integral_congr (g := fun x => 0 + (1 / h) * x + (-1 / h ^ 2) * x ^ 2)
        (fun x _ => by simp only; field_simp; ring), P]; field_simp; ring
    · rw [intervalIntegral.integral_congr (g := fun x => 0 + 0 * x + (1 / h ^ 2) * x ^ 2)
        (fun x _ => by simp only; field_simp; ring), P]; field_simp; ring
  have entry : ∀ (s s' : Fin 3 → Fin 2),
      elemMass a h s s' = ∏ i, (if s i = s' i then h / 3 else h / 6) := by
    intro s s'
    unfold elemMass
    have hm := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
    have hs : {x : E3 | ∀ i, a i ≤ x i ∧ x i ≤ a i + h} =
        WithLp.ofLp ⁻¹' (Set.pi Set.univ fun i => Set.Icc (a i) (a i + h)) := by
      ext x; simp [Pi.le_def, forall_and]
    rw [hs]
    have := hm.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y : Fin 3 → ℝ =>
        (∏ i, localHat (a i) h (s i) (y i)) * ∏ i, localHat (a i) h (s' i) (y i))
      (Set.pi Set.univ fun i => Set.Icc (a i) (a i + h))
    refine this.trans ?_
    rw [volume_pi, Measure.restrict_pi_pi]
    simp only [← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_eq_prod
      (fun i y => localHat (a i) h (s i) y * localHat (a i) h (s' i) y)]
    exact Finset.prod_congr rfl fun i _ => one_d (a i) h hh _ _
  have hsum : ∀ f : (Fin 3 → Fin 2) → ℝ,
      ∑ s, f s = ∑ i, ∑ j, ∑ k, f ![i, j, k] := by
    intro f
    let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
      { toFun := fun p => ![p.1, p.2.1, p.2.2]
        invFun := fun s => (s 0, s 1, s 2)
        left_inv := fun p => rfl
        right_inv := fun s => by ext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]; rfl
  have quad : ∀ v : (Fin 3 → Fin 2) → ℝ,
      h ^ 3 / 216 * ∑ s, v s ^ 2 ≤
          ∑ s, v s * ∑ s', (∏ i, (if s i = s' i then h / 3 else h / 6)) * v s' ∧
        ∑ s, v s * ∑ s', (∏ i, (if s i = s' i then h / 3 else h / 6)) * v s' ≤
          27 * (h ^ 3 / 216) * ∑ s, v s ^ 2 := by
    intro v
    have hc0 : 0 ≤ h ^ 3 / 216 := by positivity
    simp only [hsum, Fin.sum_univ_two, Fin.prod_univ_three]
    simp
    generalize v ![0, 0, 0] = x0
    generalize v ![0, 0, 1] = x1
    generalize v ![0, 1, 0] = x2
    generalize v ![0, 1, 1] = x3
    generalize v ![1, 0, 0] = x4
    generalize v ![1, 0, 1] = x5
    generalize v ![1, 1, 0] = x6
    generalize v ![1, 1, 1] = x7
    constructor <;> linarith [
      mul_nonneg hc0 (sq_nonneg (x0 +x1 +x2 +x3 +x4 +x5 +x6 +x7)),
      mul_nonneg hc0 (sq_nonneg (x0 -x1 +x2 -x3 +x4 -x5 +x6 -x7)),
      mul_nonneg hc0 (sq_nonneg (x0 +x1 -x2 -x3 +x4 +x5 -x6 -x7)),
      mul_nonneg hc0 (sq_nonneg (x0 -x1 -x2 +x3 +x4 -x5 -x6 +x7)),
      mul_nonneg hc0 (sq_nonneg (x0 +x1 +x2 +x3 -x4 -x5 -x6 -x7)),
      mul_nonneg hc0 (sq_nonneg (x0 -x1 +x2 -x3 -x4 +x5 -x6 +x7)),
      mul_nonneg hc0 (sq_nonneg (x0 +x1 -x2 -x3 -x4 -x5 +x6 +x7)),
      mul_nonneg hc0 (sq_nonneg (x0 -x1 -x2 +x3 -x4 +x5 +x6 -x7))]
  have spec : sInf (spectrum ℝ (elemMass a h)) = h ^ 3 / 216 ∧
      sSup (spectrum ℝ (elemMass a h)) = 27 * (h ^ 3 / 216) := by
    generalize elemMass a h = M at entry
    have hM := entry
    have hherm : M.IsHermitian := by
      ext s s'; simp [Matrix.conjTranspose_apply, hM, eq_comm]
    have hb : ∀ x ∈ spectrum ℝ M, h ^ 3 / 216 ≤ x ∧ x ≤ 27 * (h ^ 3 / 216) := by
      intro x hx
      rw [hherm.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨j, rfl⟩ := hx
      have hw := hherm.mulVec_eigenvectorBasis j
      have hn : ∑ s, hherm.eigenvectorBasis j s ^ 2 = 1 := by
        have := (hherm.eigenvectorBasis).orthonormal.1 j
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
        simpa using this
      have hq : ∑ s, hherm.eigenvectorBasis j s * ∑ s', M s s' * hherm.eigenvectorBasis j s' =
          hherm.eigenvalues j := by
        have : ∀ s, ∑ s', M s s' * hherm.eigenvectorBasis j s' =
            hherm.eigenvalues j * hherm.eigenvectorBasis j s := fun s => congrFun hw s
        simp only [this]
        have : ∑ s, hherm.eigenvectorBasis j s *
            (hherm.eigenvalues j * hherm.eigenvectorBasis j s) =
            hherm.eigenvalues j * ∑ s, hherm.eigenvectorBasis j s ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
        rw [this, hn, mul_one]
      have := quad (hherm.eigenvectorBasis j)
      simp only [hM, hn, mul_one] at this hq
      rw [hq] at this
      exact this
    have hmem : ∀ (x : ℝ) (v : (Fin 3 → Fin 2) → ℝ), v ≠ 0 → M.mulVec v = x • v →
        x ∈ spectrum ℝ M := by
      intro x v hv hMv
      rw [spectrum.mem_iff]
      intro hu
      have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hu
      apply hv
      apply hinj
      simp [Matrix.sub_mulVec, hMv, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    have hmax : 27 * (h ^ 3 / 216) ∈ spectrum ℝ M := by
      refine hmem _ (fun _ => 1) (fun h0 => by simpa using congrFun h0 0) ?_
      ext s
      obtain ⟨i, j, k, rfl⟩ : ∃ i j k, s = ![i, j, k] :=
        ⟨s 0, s 1, s 2, by ext t; fin_cases t <;> rfl⟩
      simp only [Matrix.mulVec, dotProduct, hM, hsum, Fin.sum_univ_two, Fin.prod_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring
    have hmin : h ^ 3 / 216 ∈ spectrum ℝ M := by
      refine hmem _ (fun s => ∏ i, (if s i = 0 then (1 : ℝ) else -1))
        (fun h0 => by simpa [Fin.prod_univ_three] using congrFun h0 ![0, 0, 0]) ?_
      ext s
      obtain ⟨i, j, k, rfl⟩ : ∃ i j k, s = ![i, j, k] :=
        ⟨s 0, s 1, s 2, by ext t; fin_cases t <;> rfl⟩
      simp only [Matrix.mulVec, dotProduct, hM, hsum, Fin.sum_univ_two, Fin.prod_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring
    exact ⟨(IsLeast.csInf_eq ⟨hmin, fun x hx => (hb x hx).1⟩),
      (IsGreatest.csSup_eq ⟨hmax, fun x hx => (hb x hx).2⟩)⟩
  unfold condNum eigMin eigMax
  rw [spec.1, spec.2]
  refine ⟨rfl, rfl, ?_⟩
  field_simp
