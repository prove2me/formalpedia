-- Prove2me | solution 1 for GlobalTheory.T.pseudocoefficient_separation_of_harish_chandra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:25:32.077103+00:00
-- url     : https://prove2.me/submissions/e56944bb-7a08-457c-b0b3-806a977a5a21

import Mathlib
import Definitions.hex_45.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientSeparationOfHarishChandra
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_79.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientSeparationOfHarishChandraStatement
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_SepPseudo_pseudoCoeffSeparation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.HarishChandraAnalyticity → GlobalTheory.Published.PseudoCoefficientUpq → GlobalTheory.Published.HarishChandraCharacters → GlobalTheory.Published.LanglandsClassification → GlobalTheory.IndefiniteRowSideFullHecke.PseudoCoefficientSeparation.PseudoCoeffSeparation := by
  first | exact @GlobalTheory.SepPseudo.pseudoCoeffSeparation | exact GlobalTheory.SepPseudo.pseudoCoeffSeparation | (intros; apply GlobalTheory.SepPseudo.pseudoCoeffSeparation <;> assumption)
end _root_.GlobalTheory.T
