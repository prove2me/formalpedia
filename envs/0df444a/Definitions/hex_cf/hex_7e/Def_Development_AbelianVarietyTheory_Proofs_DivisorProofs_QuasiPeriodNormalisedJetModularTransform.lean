-- Prove2me | Definitions.hex_cf.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPeriodNormalisedJetModularTransform
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPeriodNormalisedJetModularTransform
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:58:17.577066+00:00
-- url     : https://prove2.me/theorems/cf7ec6f1-5bfe-51ba-9948-c54b9873961b
-- title:
--   Quasi Period Normalised Jet Modular Transform
-- statement:
--   Definitions and structural lemmas for Quasi Period Normalised Jet Modular Transform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiPeriodNormalisedJetModularTransform.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_7d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinLatticeJetSl2IntSmul
import Definitions.hex_fa.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetSmulDirectionStatement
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


