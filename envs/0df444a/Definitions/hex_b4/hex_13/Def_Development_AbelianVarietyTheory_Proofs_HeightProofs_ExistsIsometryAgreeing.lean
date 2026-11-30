-- Prove2me | Definitions.hex_b4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsometryAgreeing
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsometryAgreeing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T04:02:38.348355+00:00
-- url     : https://prove2.me/theorems/b413a591-bcbe-5d29-a7f0-3901956bad14
-- title:
--   Exists Isometry Agreeing
-- statement:
--   Definitions and structural lemmas for Exists Isometry Agreeing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsIsometryAgreeing.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_70.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCompletedIsometryInducingHalfLevelAutomorp
import Definitions.hex_e6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAdelicUnitaryOfLatticeIsometries
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_4b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOneAddSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HalfLift
end GlobalTheory.HalfLift


