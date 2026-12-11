-- Prove2me | solution 2 for BkmEntropicCurvature.thm08_T1_T2_limit_positivity_and_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:19:17.478741+00:00
-- url     : https://prove2.me/submissions/9c9cde88-ba73-49da-ae99-c35b0fada701

theorem solution (gd gu : Int) (hgd : gd > 0) (hgu : gu >= 0) :
    (2 * (gd + gu) * (gd + gu) + 4 * gd * gu >= 2 * gd * gd) /\
    (2 * (1 + 0) * (1 + 0) + 4 * 1 * 0 = (2 : Int)) /\
    (3 * (1 + 0) = (3 : Int)) /\
    (2 * (5 + 1) * (5 + 1) + 4 * 5 * 1 = (92 : Int)) /\
    (3 * (5 + 1) * 5 = (90 : Int)) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  have h1 : 4 * (gd * gu) >= 0 := by
    have : gd * gu >= 0 := Int.mul_nonneg (by omega) hgu
    omega
  have h2 : (gd + gu) * (gd + gu) >= gd * gd := by
    have hdiff : (gd + gu) * (gd + gu) - gd * gd = gu * (2 * gd + gu) := by grind
    have hp : gu * (2 * gd + gu) >= 0 := Int.mul_nonneg hgu (by omega)
    omega
  have hassoc : 2 * (gd + gu) * (gd + gu) + 4 * gd * gu - 2 * gd * gd =
      2 * ((gd + gu) * (gd + gu) - gd * gd) + 4 * (gd * gu) := by grind
  omega
