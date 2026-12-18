-- Prove2me | Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetGaloisConjCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetGaloisConjCoefficients
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:26:53.680372+00:00
-- url     : https://prove2.me/theorems/8fb06ebf-4f35-5f69-8ebd-1291b4055c93
-- title:
--   Hilbert Eisenstein Jet Galois Conj Coefficients
-- statement:
--   Definitions and structural lemmas for Hilbert Eisenstein Jet Galois Conj Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertEisensteinJetGaloisConjCoefficients.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_10.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHilbertEisensteinFourierCoeffFamilyStatement
import Definitions.hex_03.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinSeriesRingEquivConjStatement
import Definitions.hex_fb.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutEmbInjective
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelHilbertEisensteinQuasiPeriodStatement
import Definitions.hex_ca.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitOfHilbertLatticeHasLevel
import Definitions.hex_42.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSplitLatticeTwistDiagonalCoprimeStatement
import Definitions.hex_cc.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertLatticeTwistHasLevel
import Definitions.hex_a8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaConstTermEqRationalValue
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


