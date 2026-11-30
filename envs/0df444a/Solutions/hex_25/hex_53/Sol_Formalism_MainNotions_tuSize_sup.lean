-- Prove2me | solution 1 for Formalism.MainNotions.tuSize_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:02:24.686325+00:00
-- url     : https://prove2.me/submissions/e6b3e8a7-e842-402c-8547-2260f842de8b

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Theorems.hex_43.hex_f1.Thm_Formalism_MainNotions_GlobalTheoryTheory_tuSize_fam
import Theorems.hex_5c.hex_47.Thm_Formalism_MainNotions_StandardLattice_familyLevelSectionB_holds
import Theorems.hex_cb.hex_1c.Thm_Formalism_MainNotions_StandardLattice_weylLawStatement_eventually


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution (C3 : ℝ) (hC3 : 0 ≤ C3) (eps : ℝ) (h1 : 0 < eps) (h2 : eps < 1 / 52) :
    ∃ cT : ℝ → ℝ, ∀ Fm : FamP eps, cT Fm.CYL ≤ Fm.CTu → StandardLattice.FamilyMassVolumeBounds Fm → StandardLattice.FamilyTheoremThree Fm C3 → StandardLattice.FamilyPartFour Fm C3 →
      TuSize Fm := by
  refine ⟨fun y => Classical.choose (StandardLattice.weylLawStatement_eventually eps (max 5 (y + 1)) C3 h1 h2 hC3), fun Fm hle p2 p3 p4 => ?_⟩
  have hC := Classical.choose_spec (StandardLattice.weylLawStatement_eventually eps (max 5 (Fm.CYL + 1)) C3 h1 h2 hC3)
  obtain ⟨x0, hx0⟩ := StandardLattice.familyLevelSectionB_holds Fm C3 p4 (max 5 (Fm.CYL + 1))
  refine GlobalTheoryTheory.tuSize_fam Fm _ x0 (fun x hx hx1 i => ?_) hle
  have q4 := p4 x hx1 i
  exact hC (Fm.D x i) (Fm.L x i).sc (Fm.L_eps x i) (p2 x i) (p3 x i) q4.1 q4.2.1 (hx0 x hx hx1 i)
end Formalism.MainNotions
