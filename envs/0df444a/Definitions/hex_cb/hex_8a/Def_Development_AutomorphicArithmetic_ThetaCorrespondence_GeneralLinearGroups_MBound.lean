-- Prove2me | Definitions.hex_cb.hex_8a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MBound
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T06:06:52.941138+00:00
-- url     : https://prove2.me/theorems/cb8a1f59-f30f-5c4b-9e67-1c9d7554bf47
-- title:
--   MBound
-- statement:
--   Definitions and structural lemmas for MBound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/MBound.lean

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ff.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAverage
import Definitions.hex_66.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasis
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas


