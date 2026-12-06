-- Prove2me | Definitions.hex_bc.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FMultOne
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FMultOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T19:04:23.356291+00:00
-- url     : https://prove2.me/theorems/bc4dad1d-a7a3-5d63-9d8f-b64550679fc6
-- title:
--   FMult One
-- statement:
--   Definitions and structural lemmas for FMult One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/FMultOne.lean

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_79.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_MCellone
import Definitions.hex_a3.hex_5a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FPiece
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red


