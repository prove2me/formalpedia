-- Prove2me | solution 1 for BenchmarkTracking.Verification.lemma_3_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:51:55.730174+00:00
-- url     : https://prove2.me/submissions/b6c12be6-cefa-4e37-9c4d-296b3b998404
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE
import Theorems.hex_28.hex_75.Thm_BenchmarkTracking_Verification_lemma_3_3_indep
import Theorems.hex_41.hex_9c.Thm_BenchmarkTracking_Verification_lemma_3_3_pde

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open BenchmarkTracking.Verification

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    (∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      IndepFun (fun ω (t : ℝ) => regG M B h t ω) (fun ω (t : ℝ) => procR M ρ B r t ω) Pr) ∧
    IsClassicalSol315 M ρ (phiRep M ρ Pr B) :=
  ⟨lemma_3_3_indep M ρ Pr B hB, lemma_3_3_pde M hM ρ hρ0 hσB Pr B hB⟩
