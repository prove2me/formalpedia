-- Prove2me | solution 2 for ExactVacuumAtlas.Schwarzschild.PG.hasDerivAt_qf
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:01:44.764017+00:00
-- url     : https://prove2.me/submissions/68b2e67e-43f2-4599-9b88-a6dc89caec5e

import Mathlib
import Definitions.hex_a4.hex_4c.Def_Atlas_Schwarzschild_PGDefs
import Theorems.hex_34.hex_82.Thm_GeneralRelativity_IncompressibleSphere_pressure_compactness_and_surface_matching

open Set GeneralRelativity ExactVacuumAtlas.Schwarzschild.PG

private lemma exterior_lapse_derivative_at_matched_surface (S : IncompressibleSphere) :
    HasDerivAt S.gttOut (S.Ra / S.Rc ^ 2) S.Ra := by
  obtain ⟨_, _, hmatch, _, hglue, _, _⟩ := S.pressure_compactness_and_surface_matching
  have hright : HasDerivWithinAt S.gttOut (S.Ra / S.Rc ^ 2) (Ici S.Ra) S.Ra := by
    apply hglue.hasDerivWithinAt.congr_of_mem _ (self_mem_Ici)
    intro y hy
    rcases eq_or_lt_of_le (mem_Ici.mp hy) with hy | hy
    · subst y
      simpa [IncompressibleSphere.gttGlue] using hmatch.symm
    · simp [IncompressibleSphere.gttGlue, not_le_of_gt hy]
  have hs : DifferentiableAt ℝ S.gttOut S.Ra := by
    unfold IncompressibleSphere.gttOut
    exact ((hasDerivAt_const S.Ra (1 : ℝ)).sub
      ((hasDerivAt_const S.Ra S.rs).div (hasDerivAt_id S.Ra) S.Ra_pos.ne')).differentiableAt
  have hderiv := hright.derivWithin (uniqueDiffWithinAt_Ici S.Ra)
  rw [hs.derivWithin (uniqueDiffWithinAt_Ici S.Ra)] at hderiv
  simpa only [hderiv] using hs.hasDerivAt

theorem solution {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) :
    HasDerivAt (fun u => qf M u) (-(qf M r) / (2 * r)) r := by
  rcases hM.eq_or_lt with hzero | hmass
  · have hzero' : M = 0 := hzero.symm
    subst M
    simpa [qf] using (hasDerivAt_const r (0 : ℝ))
  let S : IncompressibleSphere :=
    ⟨2 * r, r, 1, by positivity, hr, by linarith, by norm_num⟩
  have hsrs : S.rs = r / 4 := by
    unfold IncompressibleSphere.rs
    change r ^ 3 / (2 * r) ^ 2 = r / 4
    field_simp <;> norm_num
  have hsrs0 : S.rs ≠ 0 := by rw [hsrs]; positivity
  have ha : HasDerivAt S.gttOut (r / (2 * r) ^ 2) r :=
    exterior_lapse_derivative_at_matched_surface S
  have eqfun (u : ℝ) : (2 * M / S.rs) * (1 - S.gttOut u) = 2 * M / u := by
    rw [show 1 - S.gttOut u = S.rs / u by unfold IncompressibleSphere.gttOut; ring]
    rw [div_mul_div_comm, mul_comm S.rs u, mul_div_mul_right _ _ hsrs0]
  have hrate :
      (2 * M / S.rs) * (0 - r / (2 * r) ^ 2) = -(2 * M / r) / r := by
    rw [hsrs]
    field_simp <;> ring
  have hb : HasDerivAt (fun u => 2 * M / u) (-(2 * M / r) / r) r := by
    have hscaled : HasDerivAt (fun u : ℝ => (2 * M / S.rs) * (1 - S.gttOut u))
        ((2 * M / S.rs) * (0 - r / (2 * r)^2)) r :=
      (((hasDerivAt_const r (1 : ℝ)).sub ha).const_mul (2 * M / S.rs))
    simpa only [eqfun, hrate] using hscaled
  have hval : 0 < 2 * M / r := by positivity
  have hroot : 0 < Real.sqrt (2 * M / r) := Real.sqrt_pos.2 hval
  have hsq := Real.sq_sqrt hval.le
  have hscalar : (-(2 * M / r) / r) / (2 * Real.sqrt (2 * M / r)) =
      -(Real.sqrt (2 * M / r)) / (2 * r) := by
    calc
      _ = (-(Real.sqrt (2 * M / r) ^ 2) / r) / (2 * Real.sqrt (2 * M / r)) := by rw [hsq]
      _ = _ := by field_simp [hr.ne', hroot.ne'] <;> ring
  simpa [qf, hscalar] using hb.sqrt hval.ne'
