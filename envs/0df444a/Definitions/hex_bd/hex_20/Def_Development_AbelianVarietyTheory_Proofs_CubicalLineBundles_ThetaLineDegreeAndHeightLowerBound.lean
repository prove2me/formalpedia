-- Prove2me | Definitions.hex_bd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDegreeAndHeightLowerBound
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDegreeAndHeightLowerBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:03:32.887463+00:00
-- url     : https://prove2.me/theorems/bd20e41c-b27c-55f4-9a49-494348d42006
-- title:
--   Theta Line Degree And Height Lower Bound
-- statement:
--   Definitions and structural lemmas for Theta Line Degree And Height Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ThetaLineDegreeAndHeightLowerBound.lean

import Mathlib
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_17.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KeyFormulaPowAndDegree
import Definitions.hex_3d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerFormStatement
import Definitions.hex_8a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaPolynomialLowerBoundOfThetaLineDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM
open scoped nonZeroDivisors ComplexOrder
namespace GlobalTheory
end GlobalTheory


