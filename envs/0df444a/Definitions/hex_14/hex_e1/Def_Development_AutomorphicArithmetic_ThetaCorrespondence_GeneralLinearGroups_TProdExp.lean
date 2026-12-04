-- Prove2me | Definitions.hex_14.hex_e1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TProdExp
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TProdExp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T19:18:09.394478+00:00
-- url     : https://prove2.me/theorems/14e15eca-3cbe-52bc-9911-79d872ab962a
-- title:
--   TProd Exp
-- statement:
--   Definitions and structural lemmas for TProd Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/TProdExp.lean

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_65.hex_a5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TCells
import Definitions.hex_f0.hex_ae.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TScalarProd
import Definitions.hex_27.hex_1f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TScalarFull
import Definitions.hex_44.hex_a3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TSchur
import Definitions.hex_d3.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TSplit
import Definitions.hex_19.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TUnitcent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas


