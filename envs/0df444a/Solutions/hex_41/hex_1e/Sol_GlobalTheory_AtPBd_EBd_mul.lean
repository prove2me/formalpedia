-- Prove2me | solution 1 for GlobalTheory.AtPBd.EBd.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:08:40.112031+00:00
-- url     : https://prove2.me/submissions/fe7bbe45-a973-4f70-83aa-e3a8d7633e80

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.AtPBd
namespace EBd
theorem _root_.solution {n : ℕ} {A B : Matrix (Fin n) (Fin n) (PadicAlgCl p)} {a b : ℝ} (hA : EBd A a) (hB : EBd B b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : EBd (A * B) (a * b) := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ha
end EBd
end GlobalTheory.AtPBd
