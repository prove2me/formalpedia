-- Prove2me | solution 1 for BenchmarkTracking.Verification.lemma_3_3_pde
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:47.575652+00:00
-- url     : https://prove2.me/submissions/1c604188-9bf8-4d22-9964-16edee1cb684
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_49.hex_50.Thm_BenchmarkTracking_Verification_phi_C2
import Theorems.hex_20.hex_0d.Thm_BenchmarkTracking_Verification_phi_pde_interior
import Theorems.hex_78.hex_66.Thm_BenchmarkTracking_Verification_phi_neumann_r
import Theorems.hex_9b.hex_18.Thm_BenchmarkTracking_Verification_phi_neumann_h

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open BenchmarkTracking.Verification in
theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    IsClassicalSol315 M ρ (phiRep M ρ Pr B) := by
  unfold IsClassicalSol315
  intro S
  exact ⟨phi_C2 M hM ρ hρ0 hσB Pr B hB, phi_pde_interior M hM ρ hρ0 hσB Pr B hB,
    phi_neumann_r M hM ρ hρ0 hσB Pr B hB, phi_neumann_h M hM ρ hρ0 hσB Pr B hB⟩
