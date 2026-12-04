-- Prove2me | solution 1 for GlobalTheory.GJReg.SpanLat.intM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:51.279899+00:00
-- url     : https://prove2.me/submissions/77362e95-7653-40ff-8065-fc08cd29903f

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_b7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzLocallyConstantSupportStatement
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMatrixLeftFactorStatement
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletionStatement
import Definitions.hex_d6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepFunctionIndicatorSpanStatement
import Definitions.hex_8c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNetIntegralMatricesStatement
import Definitions.hex_ec.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalSchwartzLatticeCombination
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GJReg
open GlobalTheory.GJReg.SpanLat
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.GJReg.SpanLat
theorem _root_.solution : (1 : Matrix (Fin n) (Fin n) k) ∈ intM k (Fin n) (Fin n) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _
end GlobalTheory.GJReg.SpanLat
