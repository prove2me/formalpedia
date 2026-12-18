-- Prove2me | Definitions.hex_ce.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinCoefficientValuationBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinCoefficientValuationBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:24:23.632495+00:00
-- url     : https://prove2.me/theorems/ce3de224-8759-5ae1-9dcf-6f754b1452c7
-- title:
--   Hilbert Eisenstein Coefficient Valuation Bound
-- statement:
--   Definitions and structural lemmas for Hilbert Eisenstein Coefficient Valuation Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinCoefficientValuationBound.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_94.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastAtEmbeddingRingOps
import Definitions.hex_10.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHilbertEisensteinFourierCoeffFamilyStatement
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaFactorPowTwoMul
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelHilbertEisensteinQuasiPeriodStatement
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitOfHilbertLatticeHasLevelStatement
import Definitions.hex_09.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastInverseDifferentElement
import Definitions.hex_1a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastRatCastAndExpRat
import Definitions.hex_35.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaConstTermEqRationalValueStatement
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


