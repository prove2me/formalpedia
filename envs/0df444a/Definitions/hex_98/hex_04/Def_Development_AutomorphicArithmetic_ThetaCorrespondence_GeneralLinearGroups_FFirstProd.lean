-- Prove2me | Definitions.hex_98.hex_04.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FFirstProd
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FFirstProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T19:22:26.99302+00:00
-- url     : https://prove2.me/theorems/9804350f-c14a-5c1b-87a4-73565206c6cb
-- title:
--   FFirst Prod
-- statement:
--   Definitions and structural lemmas for FFirst Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/FFirstProd.lean

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_65.hex_a5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TCells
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


