-- Prove2me | Definitions.hex_42.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideTer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideTer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:19.943157+00:00
-- url     : https://prove2.me/theorems/42acf515-72d2-5b57-adb3-210000c450a1
-- title:
--   Imports Side Ter
-- statement:
--   Definitions and structural lemmas for Imports Side Ter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsSideTer.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_41.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinCoefficientValuationBoundStatement
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHilbertLatticeContainsAndCoordinateSizeStatement
import Definitions.hex_cc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertLatticeTwistHasLevel
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularGroupRowVecAndConjRightActions
import Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassTorsionQExpansionIntegralStatement
import Definitions.hex_94.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastAtEmbeddingRingOps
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
open GlobalTheory.WpFam
namespace GlobalTheory.HilbFam.SizeGL
end GlobalTheory.HilbFam.SizeGL


