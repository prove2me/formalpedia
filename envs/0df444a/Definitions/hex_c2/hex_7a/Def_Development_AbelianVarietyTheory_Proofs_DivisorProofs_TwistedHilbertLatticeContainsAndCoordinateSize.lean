-- Prove2me | Definitions.hex_c2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHilbertLatticeContainsAndCoordinateSize
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHilbertLatticeContainsAndCoordinateSize
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:34:52.217364+00:00
-- url     : https://prove2.me/theorems/c27a03f7-59e6-58a7-a719-b17ac5c1357f
-- title:
--   Twisted Hilbert Lattice Contains And Coordinate Size
-- statement:
--   Definitions and structural lemmas for Twisted Hilbert Lattice Contains And Coordinate Size, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHilbertLatticeContainsAndCoordinateSize.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_d4.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHilbertLatticeTwistIffLiftStatement
import Definitions.hex_fa.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastBasicPropertiesStatement
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastAtEmbeddingRingOpsStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HilbFam.TwistSize
end GlobalTheory.HilbFam.TwistSize


