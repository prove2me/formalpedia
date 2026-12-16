-- Prove2me | Definitions.hex_66.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeEqHilbertEisensteinJet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeEqHilbertEisensteinJet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:01:04.922974+00:00
-- url     : https://prove2.me/theorems/66bee458-03b4-5fcb-9148-a1f57ba26d7d
-- title:
--   Iterated Derivative Eq Hilbert Eisenstein Jet
-- statement:
--   Definitions and structural lemmas for Iterated Derivative Eq Hilbert Eisenstein Jet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeEqHilbertEisensteinJet.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_10.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHilbertEisensteinFourierCoeffFamilyStatement
import Definitions.hex_34.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIteratedDerivHilbertEisensteinSplitLatticeStatement
import Definitions.hex_ca.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitOfHilbertLatticeHasLevel
import Definitions.hex_a1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountWordWithLetterMultiplicities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
namespace GlobalTheory.HilbFam
end GlobalTheory.HilbFam


