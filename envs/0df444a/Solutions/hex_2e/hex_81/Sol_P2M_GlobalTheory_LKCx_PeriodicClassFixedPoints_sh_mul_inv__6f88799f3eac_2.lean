-- Prove2me | solution 2 for P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul_inv__6f88799f3eac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:46:58.818995+00:00
-- url     : https://prove2.me/submissions/3e48f49f-a02d-4658-b6b8-253b2675df63

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsConjOfMinpolyEqOfSeparable
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameElementSignAmbiguity
import Definitions.hex_f8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFixedUnitClassesCentralizerRegularStatement
import Definitions.hex_b9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairFormRatioLocalScalarNormStatement
import Definitions.hex_7a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteKottwitzClassesPerMinpolyAEqOne
import Theorems.hex_0a.hex_f7.Thm_P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_mul__90aac441a1bf
import Theorems.hex_1a.hex_3e.Thm_P2M_GlobalTheory_LKCx_PeriodicClassFixedPoints_sh_one__d268bd7d7248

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
theorem _root_.solution (G : HTGroup p) (e : G.Cˣ) : sh G (e : G.C) * sh G ((e⁻¹ : G.Cˣ) : G.C) = 1 := by
  rw [← sh_mul', Units.inv_mul, sh_one']
end GlobalTheory.LKCx.PeriodicClassFixedPoints
