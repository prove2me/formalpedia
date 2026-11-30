-- Prove2me | Definitions.hex_02.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointLowerBoundOfCoefficientBound
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmPointLowerBoundOfCoefficientBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:36:27.000779+00:00
-- url     : https://prove2.me/theorems/029260e8-3b71-5193-856f-0d07676cb000
-- title:
--   Cm Point Lower Bound Of Coefficient Bound
-- statement:
--   Definitions and structural lemmas for Cm Point Lower Bound Of Coefficient Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/CmPointLowerBoundOfCoefficientBound.lean

import Mathlib
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_72.hex_65.Def_ReciprocityTheory_SemistableReduction_LemmaH
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_69.hex_10.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_HermitianFormGramBlockBasis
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


