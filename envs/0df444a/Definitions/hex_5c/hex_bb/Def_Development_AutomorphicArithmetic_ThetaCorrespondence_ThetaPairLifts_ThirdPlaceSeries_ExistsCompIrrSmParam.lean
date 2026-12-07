-- Prove2me | Definitions.hex_5c.hex_bb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsCompIrrSmParam
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsCompIrrSmParam
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:14:24.689402+00:00
-- url     : https://prove2.me/theorems/5cbbfcdd-38a3-5c0b-b7be-dae2a3ed37a7
-- title:
--   Exists Comp Irr Sm Param
-- statement:
--   Definitions and structural lemmas for Exists Comp Irr Sm Param, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/ExistsCompIrrSmParam.lean

import Definitions.hex_c5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeComponents
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_c9.hex_45.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_IsRc
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_3f.hex_f8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExistsIsRc
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
namespace GlobalTheory.TypeRec
end GlobalTheory.TypeRec
end


