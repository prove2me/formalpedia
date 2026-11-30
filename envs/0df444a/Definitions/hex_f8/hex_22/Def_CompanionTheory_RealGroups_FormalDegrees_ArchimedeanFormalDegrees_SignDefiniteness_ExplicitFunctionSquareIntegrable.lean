-- Prove2me | Definitions.hex_f8.hex_22.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_SignDefiniteness_ExplicitFunctionSquareIntegrable
-- name    : CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_SignDefiniteness_ExplicitFunctionSquareIntegrable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:57:14.566893+00:00
-- url     : https://prove2.me/theorems/f822d894-e3e2-5af7-8bed-f6bc02b22ec8
-- title:
--   Explicit Function Square Integrable
-- statement:
--   Definitions and structural lemmas for Explicit Function Square Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/FormalDegrees/ArchimedeanFormalDegrees/SignDefiniteness/ExplicitFunctionSquareIntegrable.lean

import Definitions.hex_50.hex_86.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_HlamStable
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
namespace CompanionTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
end CompanionTheory.RgFd


