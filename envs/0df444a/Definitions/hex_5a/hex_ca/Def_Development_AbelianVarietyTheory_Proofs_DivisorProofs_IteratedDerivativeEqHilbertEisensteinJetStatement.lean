-- Prove2me | Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeEqHilbertEisensteinJetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeEqHilbertEisensteinJetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:26:37.491713+00:00
-- url     : https://prove2.me/theorems/5aca7520-238f-583b-aab8-83be4563ddea
-- title:
--   Iterated Derivative Eq Hilbert Eisenstein Jet Statement
-- statement:
--   Definitions and structural lemmas for Iterated Derivative Eq Hilbert Eisenstein Jet Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeEqHilbertEisensteinJetStatement.lean

import Mathlib
import Definitions.hex_66.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeEqHilbertEisensteinJet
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


