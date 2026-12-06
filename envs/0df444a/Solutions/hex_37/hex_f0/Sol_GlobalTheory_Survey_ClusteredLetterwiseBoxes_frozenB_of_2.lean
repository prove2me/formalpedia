-- Prove2me | solution 2 for GlobalTheory.Survey.ClusteredLetterwiseBoxes.frozenB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:56:22.341476+00:00
-- url     : https://prove2.me/submissions/ba21fb3b-b0f2-4d98-963b-7e719a3472a1

import Mathlib
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_4c.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ExtendedRepresentation
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_18.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThickLetterWordHypothesesOfCommonConditions
import Definitions.hex_67.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlternatingWordHypothesesEveryLatticeSurjection
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_4a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobGIsArithFrobAndSign
import Definitions.hex_84.hex_ee.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_ClusteredLetterwiseBoxes
import Theorems.hex_8e.hex_74.Thm_GlobalTheory_Survey_ClusteredLetterwiseBoxes_base_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.ClusteredLetterwiseBoxes
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.HTW
  GlobalTheory.HTW.Rec
variable {D : D7} (L : SizeData₂ D) (HW : HWOf D.loc) (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace GlobalTheory.Survey.ClusteredLetterwiseBoxes
theorem _root_.solution (C₂ : ℝ) (h : RecS.JointB L HW C₂) (h1 : InertUnr D (D.nd.l i)) (h2 : Rec.IsRowB L (D.nd.l i))
    (hP : RecS.PtIn i r ρ π) : LocalRepresentationBoundCondition L HW C₂ i r ρ π := by
  intro w hw
  refine ⟨(h i h1 h2 r ρ π hP w hw).1, fun Cx hG => ?_⟩
  obtain ⟨Wd, hB, -, -, a1, a2, a3⟩ := (h i h1 h2 r ρ π hP w hw).2 Cx hG
  exact ⟨toDat Wd, base_of L HW i r ρ π hB, a1, a2, a3⟩
end GlobalTheory.Survey.ClusteredLetterwiseBoxes
