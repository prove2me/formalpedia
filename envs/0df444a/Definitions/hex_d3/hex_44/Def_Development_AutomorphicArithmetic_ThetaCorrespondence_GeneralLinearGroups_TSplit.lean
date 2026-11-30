-- Prove2me | Definitions.hex_d3.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TSplit
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TSplit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:06:49.599003+00:00
-- url     : https://prove2.me/theorems/d3448fc0-7075-5cde-8ad4-046f8498eab5
-- title:
--   TSplit
-- statement:
--   Definitions and structural lemmas for TSplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/TSplit.lean

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_53.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInSupportOfMultiProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas
namespace UpperTheory.Lit.Cas.TSplit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end UpperTheory.Lit.Cas.TSplit


