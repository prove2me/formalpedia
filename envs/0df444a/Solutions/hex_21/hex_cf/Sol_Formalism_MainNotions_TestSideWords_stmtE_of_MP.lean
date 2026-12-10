-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.stmtE_of_MP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T08:13:59.120479+00:00
-- url     : https://prove2.me/submissions/d5fc9043-dc86-4a47-bd24-54e2fdd163bd

import Definitions.hex_1d.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear
import Definitions.hex_a8.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Proposition5Gram
import Definitions.hex_37.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_OperatorWeightBoundHolds
import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Definitions.hex_df.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TwistSubXMemSupported
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_d2.hex_17.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_SymGSupport
import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_c9.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution
import Theorems.hex_4d.hex_a6.Thm_Formalism_MainNotions_TestSideWords_stmtE_of_TenMP
import Theorems.hex_9c.hex_bc.Thm_Formalism_MainNotions_TestSideWords_tensor_operators_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.TestSideCounting
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (D : Formalism.BasicNotions.D7)
    (hM : ∀ CLa Ck Crk Cdeg : ℝ, RestMEM D CLa Ck Crk Cdeg)
    (hP : ∀ CLa Ck Crk Cdeg : ℝ, Proposition5Gram D CLa Ck Crk Cdeg 26 2 24 60) : tableLineDegreeFive.ClosedFormOfAdmitted D :=
  stmtE_of_TenMP tensor_operators_holds D hM hP
end Formalism.MainNotions.TestSideWords
