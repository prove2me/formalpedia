-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.lattice_bounds_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:10:14.8544+00:00
-- url     : https://prove2.me/submissions/52526a8f-42d2-408d-9db9-37c8f48b74ed

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_69.hex_7f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lattice_bounds_of_three_parts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (CR CA CB CK : ℝ)
    (h : admitted D HW F Cm CR CA CB CK → cocyclesToWachVectorsBoundAtGoodExtensions D HW F ∧ wachVectorSubmoduleChainBoundAtGoodExtensions D HW F ∧ rhoLift D HW F) :
    admitted D HW F Cm CR CA CB CK → localLiftingConditionsGlobal D HW F := fun hA =>
  lattice_bounds_of_three_parts D HW F (h hA).1 (h hA).2.1 (h hA).2.2
end Formalism.MainNotions.RamifiedCoefficientChains.S9
