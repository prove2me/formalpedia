-- Prove2me | solution 1 for DSReg.whitening_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:15:48.553421+00:00
-- url     : https://prove2.me/submissions/3c9e8bbc-cbdb-4e8c-97d4-d9d0b27d31cd

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsUnit A.det) :
    covMat (stdGaussian d) (fun z => A.mulVec z) = A * A.transpose ∧
    invSqrt (A * A.transpose) * A ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
    ∀ z : Fin d → ℝ, (invSqrt (covMat (stdGaussian d) (fun z => A.mulVec z))).mulVec (A.mulVec z) =
      (invSqrt (A * A.transpose) * A).mulVec z := by
  classical
  let ν := stdGaussian d
  letI : IsProbabilityMeasure ν := by dsimp [ν,stdGaussian]; infer_instance
  have lp (i : Fin d) : MemLp (fun z : Fin d → ℝ => z i) 2 ν :=
    ProbabilityTheory.IsGaussian.memLp_two_id.comp_measurePreserving (measurePreserving_eval _ i)
  have cov (i j : Fin d) : ProbabilityTheory.covariance (fun z => z i) (fun z => z j) ν =
      if i = j then 1 else 0 := by
    split_ifs with he
    · subst j
      rw [ProbabilityTheory.covariance_self (measurable_pi_apply _).aemeasurable,
        ← ProbabilityTheory.variance_id_map (measurable_pi_apply _).aemeasurable,
        show ν.map (fun z => z i) = _ from (measurePreserving_eval _ i).map_eq,
        ProbabilityTheory.variance_id_gaussianReal]
      rfl
    · exact ((ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun he).covariance_eq_zero (lp _) (lp _)
  have hc : covMat ν (fun z => A.mulVec z) = A * A.transpose := by
    ext i j
    change ProbabilityTheory.covariance (fun z => ∑ k, A i k * z k) (fun z => ∑ k, A j k * z k) ν = _
    rw [ProbabilityTheory.covariance_fun_sum_fun_sum (fun k => (lp k).const_mul _) (fun k => (lp k).const_mul _)]
    simp [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      cov, Matrix.mul_apply, mul_ite, mul_comm]
  refine ⟨hc, ?_, fun z => by rw [hc, Matrix.mulVec_mulVec]⟩
  let S := A * A.transpose
  have hu : IsUnit A := A.isUnit_iff_isUnit_det.mpr hA
  have hps : S.PosSemidef := by simpa [S] using Matrix.posSemidef_self_mul_conjTranspose A
  have hp : S.PosDef := hps.posDef_iff_isUnit.mpr (S.isUnit_iff_isUnit_det.mpr (by simpa [S] using hA.mul hA))
  have sh : IsSelfAdjoint S := hp.isHermitian
  let f := fun x : ℝ => (Real.sqrt x)⁻¹
  have pos (x : ℝ) (hx : x ∈ spectrum ℝ S) : 0 < x := by
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i,rfl⟩ := hx
    exact hp.eigenvalues_pos i
  have cf : ContinuousOn f (spectrum ℝ S) := Real.continuous_sqrt.continuousOn.inv₀ (fun x hx => (Real.sqrt_pos.mpr (pos x hx)).ne')
  have symm : (invSqrt S).transpose = invSqrt S := by
    exact (cfc_predicate (p := IsSelfAdjoint) f S).star_eq
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul]
  change invSqrt S * A * (A.transpose * (invSqrt S).transpose) = 1
  rw [symm, ← Matrix.mul_assoc, Matrix.mul_assoc (invSqrt S) A]
  change cfc f S * S * cfc f S = 1
  calc
    _ = cfc (fun x => (f x * x) * f x) S := by
      rw [cfc_mul (fun x : ℝ => f x * x) f S (cf.mul continuousOn_id) cf, cfc_mul f (fun x : ℝ => x) S cf continuousOn_id, cfc_id' ℝ S]
    _ = cfc (fun _ : ℝ => 1) S := by
      apply cfc_congr
      intro x hx
      have h := Real.mul_self_sqrt (pos x hx).le
      dsimp [f]
      field_simp [(Real.sqrt_pos.mpr (pos x hx)).ne']
      nlinarith
    _ = 1 := cfc_const_one ℝ S

end DSReg
