-- Prove2me | solution 1 for GlobalTheory.Published.discreteSeriesUpqUnique_of_classification
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:01:46.257244+00:00
-- url     : https://prove2.me/submissions/ea1bac66-1fd0-4464-bb26-d64fbff387ee

import Mathlib
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_Published_discreteSeriesUpqUnique_iff
import Theorems.hex_b9.hex_8c.Thm_GlobalTheory_LowestKTypeDetermines_dsUnique_of_dsClass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
theorem _root_.solution (h : GlobalTheory.DSId.DSClass) : DiscreteSeriesUpqUnique :=
  discreteSeriesUpqUnique_iff.2 (GlobalTheory.LowestKTypeDetermines.dsUnique_of_dsClass h)
end GlobalTheory.Published
