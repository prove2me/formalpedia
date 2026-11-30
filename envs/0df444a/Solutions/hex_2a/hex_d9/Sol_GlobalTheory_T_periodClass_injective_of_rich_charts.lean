-- Prove2me | solution 1 for GlobalTheory.T.periodClass_injective_of_rich_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:22:01.557933+00:00
-- url     : https://prove2.me/submissions/d9dffc11-ee68-45b4-babf-9abd529ef1c8

import Mathlib
import Definitions.hex_88.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassInjectiveOfRichCharts
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodClassInjectiveOfRichChartsStatement
import Theorems.hex_fa.hex_f6.Thm_GlobalTheory_AnPer_Charts_perCl_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CatCoh GlobalTheory.AnPer GlobalTheory.AnPer.Charts TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F), K.Rich → ∀ per per' : Λ →+ Hol F.V, K.perCl per = K.perCl per' → per = per' := by
  first | exact @GlobalTheory.AnPer.Charts.perCl_injective | exact GlobalTheory.AnPer.Charts.perCl_injective | (intros; apply GlobalTheory.AnPer.Charts.perCl_injective <;> assumption)
end _root_.GlobalTheory.T
