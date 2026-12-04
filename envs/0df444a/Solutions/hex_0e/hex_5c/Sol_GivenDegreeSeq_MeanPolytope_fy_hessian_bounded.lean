-- Prove2me | solution 1 for GivenDegreeSeq.MeanPolytope.fy_hessian_bounded
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T16:36:16.08759+00:00
-- url     : https://prove2.me/submissions/6ea06100-2b73-48e3-9bf5-8844daa29b9a

import Mathlib
import Definitions.hex_07.hex_ed.Def_GivenDegreeSeq_MeanPolytope_Model

open GivenDegreeSeq.MeanPolytope

noncomputable def gdsSig (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

lemma gdsSig_hasDerivAt (t : ℝ) :
    HasDerivAt gdsSig (Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have h := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) (by positivity)
  refine h.congr_deriv ?_
  ring

lemma gdsSig_deriv_le (t : ℝ) : ‖Real.exp t / (1 + Real.exp t) ^ 2‖ ≤ 1 := by
  have he := Real.exp_pos t
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
  nlinarith

theorem solution {n : ℕ} (y : Fin n → ℝ) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin n) => fy y x.ofLp) ∧
      Differentiable ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => fy y x.ofLp)) ∧
        ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => fy y x.ofLp)) x‖ ≤ C := by
  set E := EuclideanSpace ℝ (Fin n)
  let P : Fin n → (E →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  let L : Fin n → Fin n → (E →L[ℝ] ℝ) := fun i j => P i + P j
  have hp : ∀ i (x : E), HasFDerivAt (fun z : E => z.ofLp i) (P i) x :=
    fun i x => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hs : ∀ i j (x : E), HasFDerivAt (fun z : E => z.ofLp i + z.ofLp j) (L i j) x :=
    fun i j x => (hp i x).fun_add (hp j x)
  let D : E → (E →L[ℝ] ℝ) := fun x => ∑ i, y i • P i -
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), gdsSig (x.ofLp i + x.ofLp j) • L i j
  have hf : ∀ x : E, HasFDerivAt (fun z : E => fy y z.ofLp) (D x) x := by
    intro x
    have hl : ∀ i j, HasFDerivAt (fun z : E => Real.log (1 + Real.exp (z.ofLp i + z.ofLp j)))
        (gdsSig (x.ofLp i + x.ofLp j) • L i j) x := by
      intro i j
      have h1 := (((hs i j x).exp.const_add 1).log (by positivity))
      refine h1.congr_fderiv ?_
      rw [smul_smul, inv_mul_eq_div]
      rfl
    unfold fy
    refine (HasFDerivAt.fun_sum fun i _ => ?_).sub
      (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => hl i j)
    simpa [smul_eq_mul, mul_comm] using (hp i x).mul_const (y i)
  have hfd : fderiv ℝ (fun z : E => fy y z.ofLp) = D := funext fun x => (hf x).fderiv
  let D2 : E → (E →L[ℝ] E →L[ℝ] ℝ) := fun x =>
    -∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      ((Real.exp (x.ofLp i + x.ofLp j) / (1 + Real.exp (x.ofLp i + x.ofLp j)) ^ 2) • L i j).smulRight
        (L i j)
  have hD : ∀ x : E, HasFDerivAt D (D2 x) x := by
    intro x
    have h := (hasFDerivAt_const (∑ i, y i • P i) x).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasFDerivAt.fun_sum (u := Finset.univ.filter (fun j => i < j)) fun j _ =>
        (((gdsSig_hasDerivAt _).comp_hasFDerivAt x (hs i j x))).smul_const (L i j))
    refine h.congr_fderiv ?_
    simp [D2]
  refine ⟨fun x => (hf x).differentiableAt, ?_, ?_⟩
  · rw [hfd]; exact fun x => (hD x).differentiableAt
  · refine ⟨∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), ‖L i j‖ * ‖L i j‖, fun x => ?_⟩
    rw [hfd, (hD x).fderiv]
    simp only [D2]
    refine (norm_neg (E := E →L[ℝ] E →L[ℝ] ℝ) _).trans_le ?_
    refine (norm_sum_le (E := E →L[ℝ] E →L[ℝ] ℝ) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le (E := E →L[ℝ] E →L[ℝ] ℝ) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) (gdsSig_deriv_le _))
