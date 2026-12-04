-- Prove2me | Definitions.hex_2f.hex_3b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_AboveL
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_AboveL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:48:57.3307+00:00
-- url     : https://prove2.me/theorems/2f3b0602-ce28-5c17-8417-dd960a530a77
-- title:
--   Above L
-- statement:
--   Definitions and structural lemmas for Above L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CuspidalSupport/AboveL.lean

import Definitions.hex_0a.hex_8e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CuspidalSupport_CuspOfCq
import Definitions.hex_a0.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SemisimpleLevels_CsdSsOfFull
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspContragredientIsCMConjTwistOfPairedInvTranspStatement
import Definitions.hex_3f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalOfGelfandKazhdan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.ContraPair
namespace UpperTheory.Lit.Car
def DualR : Prop := LG ∧ UpperTheory.V.Lev.CsdSs
end UpperTheory.Lit.Car


