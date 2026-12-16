-- Prove2me | Definitions.hex_d7.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformedLatticeSumDerivativesEqEisensteinJets
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformedLatticeSumDerivativesEqEisensteinJets
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:44:00.559519+00:00
-- url     : https://prove2.me/theorems/d7bc7a6c-69fb-5c9e-b543-f95ff6111ca9
-- title:
--   Deformed Lattice Sum Derivatives Eq Eisenstein Jets
-- statement:
--   Definitions and structural lemmas for Deformed Lattice Sum Derivatives Eq Eisenstein Jets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeformedLatticeSumDerivativesEqEisensteinJets.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_d9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformedLatticeValueEqHilbertEisensteinValueStatement
import Definitions.hex_f6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterDEqOfEventuallyEq
import Definitions.hex_e0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedPartialDerivConstMulReindex
import Definitions.hex_eb.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinLatticeValueEqOfIsValue
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeEqHilbertEisensteinJetStatement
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
open GlobalTheory.CMVal (OF Af lattice IsCMType)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum IsEisValue polydisc)
namespace GlobalTheory.HilbFam
end GlobalTheory.HilbFam


