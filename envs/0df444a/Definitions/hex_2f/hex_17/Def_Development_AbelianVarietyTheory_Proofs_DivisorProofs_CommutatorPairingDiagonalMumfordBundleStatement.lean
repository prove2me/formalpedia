-- Prove2me | Definitions.hex_2f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingDiagonalMumfordBundleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingDiagonalMumfordBundleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:28:20.478486+00:00
-- url     : https://prove2.me/theorems/2f17c765-4b8e-5df9-8a7b-447aa1175acf
-- title:
--   Commutator Pairing Diagonal Mumford Bundle Statement
-- statement:
--   Definitions and structural lemmas for Commutator Pairing Diagonal Mumford Bundle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutatorPairingDiagonalMumfordBundleStatement.lean

import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingDiagonalMumfordBundle
import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT


