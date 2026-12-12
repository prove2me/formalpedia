-- Prove2me | Definitions.hex_58.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegralMemCmLatticePrimeTo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegralMemCmLatticePrimeTo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:39:51.80678+00:00
-- url     : https://prove2.me/theorems/58ce8f80-0e3e-5fe0-8198-2b6afba29c2e
-- title:
--   Nat Mul Integral Mem Cm Lattice Prime To
-- statement:
--   Definitions and structural lemmas for Nat Mul Integral Mem Cm Lattice Prime To, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatMulIntegralMemCmLatticePrimeTo.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_10.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorPrimeToLFiniteAdele
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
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
namespace GlobalTheory.HilbFam.LatDen
end GlobalTheory.HilbFam.LatDen


