-- Prove2me | solution 1 for HodgeComputer.EightPlaneConfiguration.certificate_defect
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @karlmpac
-- created : 2026-12-11T12:10:20.878898+00:00
-- url     : https://prove2.me/submissions/384f7625-f90f-4da8-93eb-563decdfb21a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_68.hex_34.Def_HodgeComputerEightPlaneConfiguration
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart
import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Theorems.hex_e5.hex_77.Thm_HodgeComputer_NormalChart_directional_eq_source
import Theorems.hex_3f.hex_ab.Thm_HodgeComputer_EightPlaneConfiguration_exists_strict_certificate
import Theorems.hex_9b.hex_5d.Thm_HodgeComputer_divergenceNumerator_scale
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable section

open HodgeComputer HodgeComputer.EightPlaneConfiguration MvPolynomial
open scoped BigOperators

-- The ambient dimension of the eight-plane instance is the literal `5`.
set_option allowUnsafeReducibility true
attribute [reducible] HodgeComputer.EightPlaneConfiguration.n

theorem solution :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous S.totalDegree ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous (S.totalDegree + 1)) ∧
      defect F A (NormalChart.denominator F S) 1 (NormalChart.numerator F A S W) = F ^ 2 * Q := by
  obtain ⟨Δ, M, hΔ0, hΔh, hΔrp, hMh, hE1, hE2⟩ :=
    HodgeComputer.EightPlaneConfiguration.exists_strict_certificate
  refine ⟨Δ, fun j => M j.succ, 0, hΔ0, hΔh, hΔrp, fun j => hMh j.succ, ?_⟩
  -- Split the strict first normalized equation at the chart variable.
  have hE1' : pderiv 0 F * M 0 + ∑ j : Fin 5, pderiv j.succ F * M j.succ = A * Δ := by
    simpa only [directional, Fin.sum_univ_succ] using hE1
  -- The chart numerator is the strict numerator scaled by the normal derivative.
  have hnum : NormalChart.numerator F A Δ (fun j => M j.succ)
      = fun i => NormalChart.normal F * M i := by
    funext i
    cases i using Fin.cases with
    | zero =>
        simp only [NormalChart.numerator, Fin.cases_zero, NormalChart.normal]
        rw [← hE1']
        ring
    | succ j =>
        simp only [NormalChart.numerator, Fin.cases_succ, NormalChart.normal]
  -- The chart denominator is the normal derivative times the strict denominator.
  have hden : NormalChart.denominator F Δ = NormalChart.normal F * Δ := rfl
  -- Clearing the common factor rescales the divergence numerator quadratically.
  have hdv : divergenceNumerator (NormalChart.denominator F Δ)
        (NormalChart.numerator F A Δ (fun j => M j.succ))
      = NormalChart.normal F ^ 2 * divergenceNumerator Δ M := by
    rw [hden, hnum]
    exact HodgeComputer.divergenceNumerator_scale (NormalChart.normal F) Δ M
  -- The first chart equation is an identity, so the defect collapses to
  -- `F` times the cleared divergence defect.
  have hdef : defect F A (NormalChart.denominator F Δ) 1
        (NormalChart.numerator F A Δ (fun j => M j.succ))
      = F * divergenceNumerator (NormalChart.denominator F Δ)
          (NormalChart.numerator F A Δ (fun j => M j.succ)) := by
    unfold defect
    rw [HodgeComputer.NormalChart.directional_eq_source F A Δ (fun j => M j.succ)]
    ring
  rw [hdef, hdv, hE2]
  ring
