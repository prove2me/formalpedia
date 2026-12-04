-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.lines_from_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:48.842097+00:00
-- url     : https://prove2.me/submissions/ad66df72-64d9-48b0-a782-729fe2aab75a

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_60.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_rows_gen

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
theorem _root_.solution : RowsFromRep := by
  intro K _ _ _ Γ _ _ D0 D1 B H0 H1 χ0 χ1 XE0 XE1 hL hE0 hE1 hD0 hD1
  exact ⟨rows_gen (B.amb H0 χ0 H1 χ1) hL B.ι0 _ hD0 hE0.1 hE0.2.1,
    rows_gen (B.amb H0 χ0 H1 χ1) hL B.ι1 _ hD1 hE1.1 hE1.2.1⟩
end Formalism.L2.GlobalTheoryTheory.DivPassage2
