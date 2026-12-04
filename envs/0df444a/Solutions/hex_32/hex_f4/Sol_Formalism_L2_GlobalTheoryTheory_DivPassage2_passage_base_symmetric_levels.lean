-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.passage_base_symmetric_levels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:39:18.645933+00:00
-- url     : https://prove2.me/submissions/02ba254b-371d-4093-9416-97ed9fe8216e

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_6b.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_passage_from_levels


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution : PassageAtBaseSymmetricLevels := by
  intro K _ _ _ _ E _ _ Pg r ρs k _ Pl0 T J _ F ψ Zs N S0 S1 A
  exact passage_from_levels K F.base _ _ N S0 S1 A
end Formalism.L2.GlobalTheoryTheory.DivPassage2
