-- Prove2me | solution 1 for GlobalTheory.T.exists_period_cohomologyClass_of_rich_based
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:28:33.896978+00:00
-- url     : https://prove2.me/submissions/69878705-a1a6-4816-aea5-4fc059cf3517

import Mathlib
import Definitions.hex_35.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodCohomologyClassOfRichBased
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_d1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodCohomologyClassOfRichBasedStatement
import Theorems.hex_9b.hex_e0.Thm_GlobalTheory_AnPer_Charts_exists_perCl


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
theorem _root_.solution : ∀ {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F), K.Rich → K.Based → ∀ c : H1 K.Oc, ∃ per : Λ →+ Hol F.V, c = K.perCl per := by
  first | exact @GlobalTheory.AnPer.Charts.exists_perCl | exact GlobalTheory.AnPer.Charts.exists_perCl | (intros; apply GlobalTheory.AnPer.Charts.exists_perCl <;> assumption)
end _root_.GlobalTheory.T
