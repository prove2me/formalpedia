-- Prove2me | solution 1 for UpperTheory.V.Lit.NTDescent.unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:24:36.081511+00:00
-- url     : https://prove2.me/submissions/9b733be0-966b-44f6-98c3-79381b2e2e03

import Definitions.hex_2b.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_UnitaryDescent_NTDescent
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedNonsplitExistsConjInvolutionUniformiseStatement
import Definitions.hex_f7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetOfGLintDoubleCoset
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_6a.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_UnitaryDescent_DescentUnitaryOfUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.UG UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Desc
namespace UpperTheory.V.Lit.NTDescent
theorem _root_.solution (h : NTDescent) : NTDescentU :=
  fun E _ _ _ hE p hp S hS hsp hpS n hn z hz _ => h E hE p hp S hS hsp hpS n hn z hz
end UpperTheory.V.Lit.NTDescent
