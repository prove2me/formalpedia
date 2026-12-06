-- Prove2me | solution 2 for GlobalTheory.LKCx.PeriodicClassFixedPoints.tau_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:59.539628+00:00
-- url     : https://prove2.me/submissions/7c27bcf0-d4ed-4ae5-85f9-80f0109a9b5d

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Definitions.hex_f8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFixedUnitClassesCentralizerRegularStatement
import Definitions.hex_b9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairFormRatioLocalScalarNormStatement
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKottwitzClassesPerMinpolyAEqOne
import Theorems.hex_0a.hex_f7.Thm_P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul__90aac441a1bf
import Theorems.hex_2e.hex_81.Thm_P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul_inv__6f88799f3eac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.PeriodicClassFixedPoints
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LKCx.PeriodicClassFixedPoints
theorem _root_.solution (G : HTGroup p) (β β₁ : G.Cˣ) (h : sh G β = β) (h₁ : sh G β₁ = β₁) :
    (β₁ : G.C) * sh G ((β : G.C) * ((β₁⁻¹ : G.Cˣ) : G.C)) * ((β₁⁻¹ : G.Cˣ) : G.C) =
      (β : G.C) * ((β₁⁻¹ : G.Cˣ) : G.C) := by
  have e : (β₁ : G.C) * sh G ((β₁⁻¹ : G.Cˣ) : G.C) = 1 := by
    conv_lhs => rw [← h₁]
    exact sh_mul_inv' G β₁
  rw [sh_mul', h, ← mul_assoc, e, one_mul]
end GlobalTheory.LKCx.PeriodicClassFixedPoints
