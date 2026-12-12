-- Prove2me | Definitions.hex_de.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegralMemCmLatticePrimeToStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegralMemCmLatticePrimeToStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:09:42.758496+00:00
-- url     : https://prove2.me/theorems/de5d6774-13d8-5dbc-8da3-4d358e010445
-- title:
--   Nat Mul Integral Mem Cm Lattice Prime To Statement
-- statement:
--   Definitions and structural lemmas for Nat Mul Integral Mem Cm Lattice Prime To Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatMulIntegralMemCmLatticePrimeToStatement.lean

import Mathlib
import Definitions.hex_58.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegralMemCmLatticePrimeTo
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


