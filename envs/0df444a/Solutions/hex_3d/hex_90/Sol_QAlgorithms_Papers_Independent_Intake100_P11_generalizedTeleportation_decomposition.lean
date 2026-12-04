-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P11.generalizedTeleportation_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:57:52.647782+00:00
-- url     : https://prove2.me/submissions/834032e2-03c5-4225-be0a-3f581cb9136c

import Definitions.hex_70.hex_13.Def_QAlgorithms_Papers_Independent_Intake100_P11
set_option maxHeartbeats 1200000
noncomputable section

open scoped Matrix BigOperators

open QAlgorithms.Papers.Independent.Intake100.P11

/-- PDF pp.6--7, Eqs.(7)--(11),(13): corrected ideal linear transfer, rotation
and squeezing decomposition, and singular-angle obstruction. Bell elimination
is a linear Heisenberg identity, not an assumed operational output channel.
Eq.(8)'s printed denominator is corrected as documented above. -/
theorem solution :
    (∀ theta0 theta1 : ℝ, 0 < Real.cos (theta0 - theta1) →
      let thetaPlus := theta0 + theta1
      let thetaMinus := theta0 - theta1
      let r := Real.artanh (Real.sin thetaMinus)
      IsOneModeSymplectic (teleportationMatrix thetaPlus thetaMinus) ∧
      Real.tanh r = Real.sin thetaMinus ∧
      teleportationMatrix thetaPlus thetaMinus = teleportationHyperbolic thetaPlus r ∧
      teleportationMatrix thetaPlus thetaMinus =
        quadratureRotationMatrix (-thetaPlus / 2 + Real.pi / 4) * quadratureSqueezeMatrix r *
          quadratureRotationMatrix (-thetaPlus / 2 - Real.pi / 4) ∧
      ∀ (input output readings : Fin 2 → ℝ),
        (bellOutputMatrix theta0 theta1).mulVec output +
          (bellInputMatrix theta0 theta1).mulVec input = Real.sqrt 2 • readings →
        output - ((bellOutputMatrix theta0 theta1)⁻¹).mulVec (Real.sqrt 2 • readings) =
          (teleportationMatrix thetaPlus thetaMinus).mulVec input) ∧
    (∀ theta : ℝ, teleportationMatrix theta 0 = quadratureRotationMatrix (-theta)) ∧
    (∀ theta : ℝ, 0 < Real.cos theta →
      teleportationMatrix 0 theta =
        quadratureRotationMatrix (Real.pi / 4) * quadratureSqueezeMatrix (Real.artanh (Real.sin theta)) *
          quadratureRotationMatrix (-Real.pi / 4)) ∧
    (∀ thetaPlus thetaMinus : ℝ, Real.cos thetaMinus ≠ 0 →
      teleportationMatrix (thetaPlus + Real.pi) (thetaMinus + Real.pi) =
        teleportationMatrix thetaPlus thetaMinus) ∧
    (∀ theta0 theta1 : ℝ, Real.cos (theta0 - theta1) = 0 →
      ¬ Function.Injective (fun output : Fin 2 → ℝ =>
        (bellOutputMatrix theta0 theta1).mulVec output)) := by
  have detO (a b : ℝ) : (bellOutputMatrix a b).det = -Real.cos (a-b) := by
    norm_num [Matrix.det_fin_two, bellOutputMatrix, Real.cos_sub] <;> ring
  have hyper (u v : ℝ) (hv : 0 < Real.cos v) :
      Real.tanh (Real.artanh (Real.sin v)) = Real.sin v ∧
      teleportationMatrix u v = teleportationHyperbolic u (Real.artanh (Real.sin v)) := by
    have hc := Real.sin_sq_add_cos_sq v
    have hi : Real.sin v ∈ Set.Ioo (-1:ℝ) 1 := by
      constructor <;> nlinarith [sq_pos_of_pos hv, sq_nonneg (Real.sin v-1), sq_nonneg (Real.sin v+1)]
    have hroot : Real.sqrt (1-(Real.sin v)^2) = Real.cos v := by
      rw [show 1-(Real.sin v)^2=(Real.cos v)^2 by linarith, Real.sqrt_sq hv.le]
    refine ⟨Real.tanh_artanh hi,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [teleportationMatrix, teleportationHyperbolic, Real.sinh_artanh hi, Real.cosh_artanh hi, hroot] <;> ring
  have decomp (u r : ℝ) : teleportationHyperbolic u r =
      quadratureRotationMatrix (-u/2+Real.pi/4) * quadratureSqueezeMatrix r *
        quadratureRotationMatrix (-u/2-Real.pi/4) := by
    let l := -u/2+Real.pi/4
    let t := -u/2-Real.pi/4
    change teleportationHyperbolic u r = quadratureRotationMatrix l * quadratureSqueezeMatrix r * quadratureRotationMatrix t
    have hs : l+t= -u := by dsimp [l,t]; ring
    have hd : l-t=Real.pi/2 := by dsimp [l,t]; ring
    have c1 := Real.cos_add l t
    have s1 := Real.sin_add l t
    have c2 := Real.cos_sub l t
    have s2 := Real.sin_sub l t
    rw [hs, Real.cos_neg] at c1
    rw [hs, Real.sin_neg] at s1
    rw [hd, Real.cos_pi_div_two] at c2
    rw [hd, Real.sin_pi_div_two] at s2
    have hp : Real.cosh r + Real.sinh r = Real.exp r := Real.cosh_add_sinh r
    have hn : Real.cosh r - Real.sinh r = Real.exp (-r) := Real.cosh_sub_sinh r
    unfold quadratureSqueezeMatrix
    generalize Real.exp (-r) = n at hn ⊢
    generalize Real.exp r = p at hp ⊢
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [teleportationHyperbolic, quadratureRotationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> grind +ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b hv
    dsimp only
    obtain ⟨ht,hh⟩ := hyper (a+b) (a-b) hv
    refine ⟨?_,ht,hh,hh.trans (decomp _ _),?_⟩
    · norm_num [IsOneModeSymplectic, teleportationMatrix]
      field_simp [hv.ne']
      nlinarith only [Real.sin_sq_add_cos_sq (a+b),Real.sin_sq_add_cos_sq (a-b)]
    · intro input output readings h
      have hOT : bellOutputMatrix a b * teleportationMatrix (a+b) (a-b) = -bellInputMatrix a b := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          norm_num [bellOutputMatrix, teleportationMatrix, bellInputMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
          field_simp [hv.ne'] <;>
          simp only [Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub] <;>
          grind +ring [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
      have hunit : IsUnit (bellOutputMatrix a b).det := by rw [detO]; exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hv.ne')
      have he : Real.sqrt 2 • readings = (bellOutputMatrix a b).mulVec
          (output - (teleportationMatrix (a+b) (a-b)).mulVec input) := by
        rw [← h, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hOT, Matrix.neg_mulVec, sub_neg_eq_add]
      rw [he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      abel
  · intro u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [teleportationMatrix, quadratureRotationMatrix]
  · intro v hv
    simpa [neg_div] using (hyper 0 v hv).2.trans (decomp 0 (Real.artanh (Real.sin v)))
  · intro u v hv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [teleportationMatrix, Real.sin_add_pi, Real.cos_add_pi] <;> ring
  · intro a b h inj
    have hu := Matrix.mulVec_injective_iff_isUnit.mp (show Function.Injective (bellOutputMatrix a b).mulVec from inj)
    have hd := hu.map (Matrix.detMonoidHom : Mat2 →* ℝ)
    change IsUnit (bellOutputMatrix a b).det at hd
    rw [detO,h,neg_zero] at hd
    exact hd.ne_zero rfl
