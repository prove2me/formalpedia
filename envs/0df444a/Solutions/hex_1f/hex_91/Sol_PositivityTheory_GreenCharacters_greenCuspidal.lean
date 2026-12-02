-- Prove2me | solution 1 for PositivityTheory.GreenCharacters.greenCuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:24:13.874273+00:00
-- url     : https://prove2.me/submissions/5c158dfc-5408-4638-94a1-2432324b708c

import Definitions.hex_47.hex_8b.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_LabelMapNonempty
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_a9.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_GreenCuspLabels_GreenCuspidal
import Theorems.hex_5e.hex_a7.Thm_PositivityTheory_GreenCharacters_green
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_Published_GreenCuspidal_green


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory
open Formalism.IrreducibleCountingLemmas.TYPES hiding zIdem IsCuspidal rootsBar
open ReciprocityTheory.Ty.Fin GlobalTheory.GLq GlobalTheory.CompanionTheory.TyFin.CuspIff GlobalTheory.CompanionTheory.TyFin.CuspLabel
noncomputable section
open PositivityTheory PositivityTheory.GreenCharacters
variable {g : ℕ} [Fact g.Prime]
namespace PositivityTheory.GreenCharacters
theorem _root_.solution : GlobalTheory.Published.GreenCuspidal := green
end PositivityTheory.GreenCharacters
