-- Prove2me | Definitions.hex_1e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralDiscMulCoordsOfCmFieldIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralDiscMulCoordsOfCmFieldIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:54:13.320345+00:00
-- url     : https://prove2.me/theorems/1e5cbc62-da8a-5412-8b93-50baf4355bee
-- title:
--   Is Integral Disc Mul Coords Of Cm Field Integral Statement
-- statement:
--   Definitions and structural lemmas for Is Integral Disc Mul Coords Of Cm Field Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralDiscMulCoordsOfCmFieldIntegralStatement.lean

import Mathlib
import Definitions.hex_7d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralDiscMulCoordsOfCmFieldIntegral
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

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
open IsDedekindDomain
open GlobalTheory.CMVal (OF Af lattice IsBaseCond IsFinSetSplitPlacesCoprimeConductor condQ hatO)
open GlobalTheory.LatVal (OneOver)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (a0)


