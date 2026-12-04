-- Prove2me | solution 1 for GlobalTheory.T.intertwining_map_into_induced_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:10.667888+00:00
-- url     : https://prove2.me/submissions/21d15b7c-b5be-49a3-a768-00c4e109250e

import Mathlib
import Definitions.hex_c9.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeft
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_f8.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedLeftStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_55.hex_8b.Thm_GlobalTheory_KSplitInd_mapA_mem_indSp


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a a' : ℕ) (α β : kˣ →* ℂˣ) (l : (Matrix (Fin a) (Fin a) k → ℂ) → ℂ), IsSmU β →
    IsEqv (α / β) (((a + a' : ℕ) : ℂ) / 2) l → ∀ Φ ∈ SB (Matrix (Fin a) (Fin (a + a')) k), mapA a' l (α / β) β Φ ∈ indSp a a' α β := by
  first | exact @GlobalTheory.KSplitInd.mapA_mem_indSp | exact GlobalTheory.KSplitInd.mapA_mem_indSp | (intros; apply GlobalTheory.KSplitInd.mapA_mem_indSp <;> assumption)
end _root_.GlobalTheory.T
