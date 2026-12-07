-- Prove2me | solution 1 for GlobalTheory.T.intertwining_map_into_induced_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:41:27.412658+00:00
-- url     : https://prove2.me/submissions/8700e4cf-47d4-413e-be84-73840768d2f1

import Mathlib
import Definitions.hex_f2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedRight
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_cc.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedRightStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_73.hex_a2.Thm_GlobalTheory_KSplit_mapB_mem_indSp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a a' : ℕ) (α β : kˣ →* ℂˣ) (l : (Matrix (Fin a') (Fin a') k → ℂ) → ℂ), IsSmU α →
    IsEqv (α / β) (((a + a' : ℕ) : ℂ) / 2) l → ∀ Ψ ∈ SB (Matrix (Fin a') (Fin (a + a')) k), mapB a l (α / β) α Ψ ∈ indSp a a' α β := by
  first | exact @GlobalTheory.KSplit.mapB_mem_indSp | exact GlobalTheory.KSplit.mapB_mem_indSp | (intros; apply GlobalTheory.KSplit.mapB_mem_indSp <;> assumption)
end _root_.GlobalTheory.T
