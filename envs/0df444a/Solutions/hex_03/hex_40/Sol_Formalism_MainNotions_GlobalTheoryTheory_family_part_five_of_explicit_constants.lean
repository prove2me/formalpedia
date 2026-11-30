-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.family_part_five_of_explicit_constants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:25.708652+00:00
-- url     : https://prove2.me/submissions/967c598b-23d7-46f2-ab01-07c2d4e509a6

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_07.hex_3d.Thm_Formalism_MainNotions_GlobalTheoryTheory_rowsAF_fam
import Theorems.hex_f0.hex_1d.Thm_Formalism_MainNotions_StandardLattice_part_five_family_of_explicit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : StandardLattice.FamilyVandermondeCountExplicit Fm) : StandardLattice.PartFiveFamilyBounds Fm :=
    StandardLattice.part_five_family_of_explicit Fm h (rowsAF_fam Fm)
end Formalism.MainNotions.GlobalTheoryTheory
