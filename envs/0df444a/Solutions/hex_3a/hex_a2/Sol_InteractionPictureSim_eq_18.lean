-- Prove2me | solution 1 for InteractionPictureSim.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:34:22.496302+00:00
-- url     : https://prove2.me/submissions/a46bc012-6185-4a8c-b60c-4dd7ca16fc37

import Mathlib
import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson
import Definitions.hex_83.hex_6a.Def_InteractionPictureSim_InteractionHam

open scoped Matrix.Norms.L2Operator
open InteractionPictureSim

theorem solution {N : ℕ} (A B : Mat N) (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ)
    (ht : 0 < t) (UI : ℝ → Mat N) (hUI : IsPropagatorOn (interactionHam A B) t UI) :
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • A) * UI t =
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • (A + B)) := by
  obtain ⟨h0, hd⟩ := hUI
  letI : NormedAlgebra ℚ (Mat N) := NormedAlgebra.restrictScalars ℚ ℝ (Mat N)
  set z : Mat N := Complex.I • (A + B) with hz
  set x : Mat N := (-Complex.I) • A with hx
  let E : ℝ → Mat N := fun s => NormedSpace.exp (s • z)
  let F : ℝ → Mat N := fun s => NormedSpace.exp (s • x)
  have hE : ∀ s : ℝ, HasDerivAt E (E s * z) s := fun s => hasDerivAt_exp_smul_const z s
  have hF : ∀ s : ℝ, HasDerivAt F (F s * x) s := fun s => hasDerivAt_exp_smul_const x s
  have hFs : ∀ s : ℝ, F s = NormedSpace.exp ((-(Complex.I * (s : ℂ))) • A) := by
    intro s
    simp only [F, hx]
    congr 1
    rw [← Complex.coe_smul, smul_smul, show (s:ℂ) * -Complex.I = -(Complex.I * s) by ring]
  have hFi : ∀ s : ℝ, NormedSpace.exp ((Complex.I * (s : ℂ)) • A) = NormedSpace.exp ((-(s : ℝ)) • x) := by
    intro s
    simp only [hx]
    congr 1
    rw [← Complex.coe_smul, smul_smul, show ((-s:ℝ):ℂ) * -Complex.I = Complex.I * s by push_cast; ring]
  have hcomm : ∀ s : ℝ, F s * x = x * F s := fun s =>
    (((Commute.refl x).smul_left s).exp_left).eq.symm.symm
  have hinv : ∀ s : ℝ, F s * NormedSpace.exp ((Complex.I * (s : ℂ)) • A) = 1 := by
    intro s
    rw [hFi s]
    simp only [F]
    rw [← NormedSpace.exp_add_of_commute]
    · simp
    · exact ((Commute.refl x).smul_left s).smul_right (-s)
  have hkey : ∀ s : ℝ, F s * interactionHam A B s = B * F s := by
    intro s
    unfold interactionHam
    rw [← mul_assoc, ← mul_assoc, hinv s, one_mul, ← hFs]
  let W : ℝ → Mat N := fun s => E s * F s * UI s
  have hW : ∀ s ∈ Set.Ico (0:ℝ) t, HasDerivWithinAt W 0 (Set.Ici s) s := by
    intro s hs
    have h1 : HasDerivWithinAt UI (-(Complex.I • (interactionHam A B s * UI s))) (Set.Ici s) s := by
      refine (hd s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Set.Icc_subset_Icc_left hs.1)
    have := (((hE s).mul (hF s)).hasDerivWithinAt (s := Set.Ici s)).mul h1
    have hFH : F s * interactionHam A B s = B * F s := hkey s
    have e1 : E s * (F s * x) * UI s = E s * (x * F s) * UI s := by rw [hcomm]
    have e2 : E s * F s * (-(Complex.I • (interactionHam A B s * UI s))) =
        -(Complex.I • (E s * (B * F s) * UI s)) := by
      rw [← hFH]; simp [mul_assoc, mul_smul_comm]
    have e3 : z * F s + x * F s - Complex.I • (B * F s) = 0 := by
      simp only [hz, hx]
      simp only [add_mul, smul_mul_assoc, smul_add, neg_smul, neg_mul]
      abel
    have hval : (E s * z * F s + E s * (F s * x)) * UI s +
        (E * F) s * -(Complex.I • (interactionHam A B s * UI s)) = 0 := by
      have : (E * F) s = E s * F s := rfl
      rw [this, e2, add_mul, hcomm]
      have e4 : E s * (z * F s + x * F s - Complex.I • (B * F s)) * UI s = 0 := by rw [e3]; simp
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] at e4 ⊢
      rw [← e4]; abel
    rw [hval] at this
    exact this
  have hcont : ContinuousOn W (Set.Icc 0 t) := by
    have hU : ContinuousOn UI (Set.Icc 0 t) := fun s hs => (hd s hs).continuousWithinAt
    have hE' : Continuous E := continuous_iff_continuousAt.2 fun s => (hE s).continuousAt
    have hF' : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
    exact ((hE'.mul hF').continuousOn).mul hU
  have hconst := constant_of_has_deriv_right_zero hcont hW t ⟨ht.le, le_rfl⟩
  have hW0 : W 0 = 1 := by simp [W, E, F, h0]
  rw [hW0] at hconst
  have h2 : F t * UI t = NormedSpace.exp ((-t) • z) := by
    have hh : NormedSpace.exp ((-t) • z) * E t = 1 := by
      simp only [E]
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl z).smul_left _).smul_right _)]
      simp
    calc F t * UI t = NormedSpace.exp ((-t) • z) * (E t * F t * UI t) := by
          rw [← mul_assoc, ← mul_assoc, hh, one_mul]
      _ = _ := by simp only [W] at hconst; rw [hconst, mul_one]
  rw [← hFs t] 
  rw [h2]
  congr 1
  simp only [hz]
  rw [← Complex.coe_smul, smul_smul]
  congr 1
  push_cast; ring
