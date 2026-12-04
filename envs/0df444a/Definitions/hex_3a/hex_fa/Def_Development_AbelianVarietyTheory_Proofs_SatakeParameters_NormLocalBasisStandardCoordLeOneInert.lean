-- Prove2me | Definitions.hex_3a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLocalBasisStandardCoordLeOneInert
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLocalBasisStandardCoordLeOneInert
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:47:46.246298+00:00
-- url     : https://prove2.me/theorems/3afaf290-9f12-560e-a758-0378d5a2a66e
-- title:
--   Norm Local Basis Standard Coord Le One Inert
-- statement:
--   Definitions and structural lemmas for Norm Local Basis Standard Coord Le One Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLocalBasisStandardCoordLeOneInert.lean

import Mathlib
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMatrixOfOrthonormalLocalBasisAllPlaces
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_d1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeOfLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
namespace GlobalTheory.KerStd.HypCoord
end GlobalTheory.KerStd.HypCoord


