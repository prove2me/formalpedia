-- Prove2me | Definitions.hex_c0.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralQuotientComparisonFundamentalDomains
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralQuotientComparisonFundamentalDomains
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T05:59:39.957548+00:00
-- url     : https://prove2.me/theorems/c030b728-7634-5a5e-a540-830160f60f41
-- title:
--   Lintegral Quotient Comparison Fundamental Domains
-- statement:
--   Definitions and structural lemmas for Lintegral Quotient Comparison Fundamental Domains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralQuotientComparisonFundamentalDomains.lean

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqOfSetLIntegralEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
namespace GlobalTheory.CellCompare
end GlobalTheory.CellCompare


