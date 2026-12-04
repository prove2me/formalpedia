-- Prove2me | Definitions.hex_87.hex_cd.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FDecompR
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FDecompR
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T20:49:34.411281+00:00
-- url     : https://prove2.me/theorems/87cd4826-611a-5b79-8a98-9a43aecf7b88
-- title:
--   FDecomp R
-- statement:
--   Definitions and structural lemmas for FDecomp R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/FDecompR.lean

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_01.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsNeOfNeBot
import Definitions.hex_bf.hex_0a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FAssocR
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivProdChosenIrrGLPairDegreeZero
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red


