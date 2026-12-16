-- Prove2me | Definitions.hex_fa.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetSmulDirectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetSmulDirectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:17:07.943117+00:00
-- url     : https://prove2.me/theorems/fa7b4fa3-0fa7-557c-8b1a-44cbdc30319e
-- title:
--   Hilbert Eisenstein Jet Smul Direction Statement
-- statement:
--   Definitions and structural lemmas for Hilbert Eisenstein Jet Smul Direction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinJetSmulDirectionStatement.lean

import Mathlib
import Definitions.hex_4f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetSmulDirection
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


