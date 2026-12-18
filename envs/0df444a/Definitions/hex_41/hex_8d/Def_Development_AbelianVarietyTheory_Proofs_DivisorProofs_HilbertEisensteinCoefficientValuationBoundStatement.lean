-- Prove2me | Definitions.hex_41.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinCoefficientValuationBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinCoefficientValuationBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:48:23.152933+00:00
-- url     : https://prove2.me/theorems/418d0a86-c90c-5cb7-823a-0917c9aa3791
-- title:
--   Hilbert Eisenstein Coefficient Valuation Bound Statement
-- statement:
--   Definitions and structural lemmas for Hilbert Eisenstein Coefficient Valuation Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinCoefficientValuationBoundStatement.lean

import Mathlib
import Definitions.hex_ce.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinCoefficientValuationBound
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)


