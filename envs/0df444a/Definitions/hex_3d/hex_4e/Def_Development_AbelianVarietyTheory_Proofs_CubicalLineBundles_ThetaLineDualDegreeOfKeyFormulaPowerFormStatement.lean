-- Prove2me | Definitions.hex_3d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerFormStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:46:37.872643+00:00
-- url     : https://prove2.me/theorems/3d4e5dde-09e8-58be-9808-5860f275010b
-- title:
--   Theta Line Dual Degree Of Key Formula Power Form Statement
-- statement:
--   Definitions and structural lemmas for Theta Line Dual Degree Of Key Formula Power Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ThetaLineDualDegreeOfKeyFormulaPowerFormStatement.lean

import Mathlib
import Definitions.hex_48.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ThetaLineDualDegreeOfKeyFormulaPowerForm
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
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


