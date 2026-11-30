-- Prove2me | Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRetractionOfMonicPolynomialsHaveRoots
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRetractionOfMonicPolynomialsHaveRoots
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:59.715339+00:00
-- url     : https://prove2.me/theorems/bf55e2de-1778-5c8b-acd7-26b1b863d10e
-- title:
--   Exists Retraction Of Monic Polynomials Have Roots
-- statement:
--   Definitions and structural lemmas for Exists Retraction Of Monic Polynomials Have Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionOfMonicPolynomialsHaveRoots.lean

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
namespace GlobalTheory
open Polynomial
end GlobalTheory


