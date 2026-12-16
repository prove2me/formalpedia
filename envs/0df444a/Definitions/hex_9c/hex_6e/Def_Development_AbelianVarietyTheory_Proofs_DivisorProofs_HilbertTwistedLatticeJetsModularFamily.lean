-- Prove2me | Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertTwistedLatticeJetsModularFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertTwistedLatticeJetsModularFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:28:32.557795+00:00
-- url     : https://prove2.me/theorems/9c6e9b65-ca78-509d-a065-043f3486e4dc
-- title:
--   Hilbert Twisted Lattice Jets Modular Family
-- statement:
--   Definitions and structural lemmas for Hilbert Twisted Lattice Jets Modular Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertTwistedLatticeJetsModularFamily.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_64.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSLTwoPermutedModularFamilyIffValuesStatement
import Definitions.hex_95.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPeriodNormalisedJetModularTransformStatement
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertLatticeTwistHasLevelStatement
import Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertLatticeTwistByMatrixModNMulSL2ZStatement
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
namespace GlobalTheory.HilbFam
end GlobalTheory.HilbFam


