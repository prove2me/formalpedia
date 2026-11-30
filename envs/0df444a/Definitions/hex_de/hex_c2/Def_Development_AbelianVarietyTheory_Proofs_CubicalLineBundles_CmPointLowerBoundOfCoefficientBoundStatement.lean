-- Prove2me | Definitions.hex_de.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointLowerBoundOfCoefficientBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointLowerBoundOfCoefficientBoundStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:49:30.198807+00:00
-- url     : https://prove2.me/theorems/dec2238d-7f2e-47de-acc4-b5cd290ed3fb
-- title:
--   Cm Point Lower Bound Of Coefficient Bound Statement
-- statement:
--   Definitions and structural lemmas for Cm Point Lower Bound Of Coefficient Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmPointLowerBoundOfCoefficientBoundStatement.lean

import Mathlib
import Definitions.hex_02.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointLowerBoundOfCoefficientBound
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


