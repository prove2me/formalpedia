-- Prove2me | Definitions.hex_f2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformedLatticeValueEqHilbertEisensteinValue
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformedLatticeValueEqHilbertEisensteinValue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:32:45.323873+00:00
-- url     : https://prove2.me/theorems/f2f05c5e-1477-5ba3-ae57-0283eb28197d
-- title:
--   Deformed Lattice Value Eq Hilbert Eisenstein Value
-- statement:
--   Definitions and structural lemmas for Deformed Lattice Value Eq Hilbert Eisenstein Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeformedLatticeValueEqHilbertEisensteinValue.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_99.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectivePair
import Definitions.hex_99.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinSummandUnitSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open GlobalTheory.CMVal (OF Af lattice IsCMType)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum IsEisValue polydisc)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord defTerm)
open GlobalTheory.CMVal (modUnits unitRel)
namespace GlobalTheory.HilbFam.BrVal
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
end GlobalTheory.HilbFam.BrVal
namespace GlobalTheory.HilbFam.BrVal
end GlobalTheory.HilbFam.BrVal


