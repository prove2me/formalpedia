-- Prove2me | Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T20:47:52.657669+00:00
-- url     : https://prove2.me/theorems/5b8b7af7-25b1-5b8b-9687-ee7a5f89d535
-- title:
--   Log XLower Family Of Theorems
-- statement:
--   Definitions and structural lemmas for Log XLower Family Of Theorems, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LogXLowerFamilyOfTheorems.lean

import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_51.hex_77.Def_Formalism_SharpRestriction_SmoothDesignExistence_LinkGLOBALPk
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_84.hex_c9.Def_Formalism_SharpRestriction_GlobalSchurBounds_PropositionTwoFiveFamilyOfAdmitted
import Definitions.hex_6f.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_Imports
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_01.hex_12.Def_Formalism_SharpRestriction_SmoothDesignExistence_AtMostOneExceptionalRealCharacter
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLd
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Wire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk Formalism.L2.GlobalTheoryTheory
structure FamGLmin (𝒞 : FamClass) (C5 : ℝ) : Prop where
  h2b : Closed 𝒞 fun Fm _ => flipTwoThree.fam0 Fm StandardLattice.MassRatio₂
  h2v : Closed 𝒞 fun Fm _ => flipTwoThree.fam0 Fm StandardLattice.BaseVolumeEqualsMass
  h3 : Closed 𝒞 fun Fm _ => flipTwoThree.fam0 Fm StandardLattice.SigmaDegreeTwoSidedBoundOfGap
  hZa : Closed 𝒞 fun Fm _ => flipTwoThree.FamilySlopeLowerOpenPart Fm
  hZb : Closed 𝒞 fun Fm _ => flipTwoThree.FamilySlopeMaxOpenPart Fm C5
  tCV : Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) u, Nonempty (flipTwoThree.ColVal (Fm.D x i) u)
  hW : Closed 𝒞 fun Fm _ => FamU Fm fun D u => Nonempty (product_first_zeroth_parts.FreeT D u)
  hμ : Closed 𝒞 fun Fm _ => FamU Fm product_first_zeroth_parts.SlopeLine
  hI : Closed 𝒞 fun Fm _ => FamU Fm LocalLatticeBases.HeckeIntegralLevelZero
  hR : Closed 𝒞 fun Fm _ => FamU Fm LocalLatticeBases.HeckeRamifiedLevelZero
  hB : Closed 𝒞 fun Fm _ => FamU Fm LocalLatticeBases.SecondBranchInclusionLength
end Formalism.MainNotions.Wire
namespace Formalism.MainNotions.Wire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
def BrExists (D : D7) (u : D.what₂.Word) : Prop := ∃ P : product_first_zeroth_parts.Pend D u, product_first_zeroth_parts.ArchimedeanSignatureMatching P
def IncidenceTransportConditionsWithoutExistence (D : D7) (u : D.what₂.Word) : Prop := product_first_zeroth_parts.UpDownIncidenceInverse D u ∧ product_first_zeroth_parts.admT D u ∧ product_first_zeroth_parts.admB D u
end Formalism.MainNotions.Wire
end


