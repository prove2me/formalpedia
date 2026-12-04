-- Prove2me | Definitions.hex_c7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdeleTensorCoordsMulDenominatorBound
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdeleTensorCoordsMulDenominatorBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:44:17.009758+00:00
-- url     : https://prove2.me/theorems/c7e4e844-1fb5-539e-b401-15beb0f15fb6
-- title:
--   Finite Adele Tensor Coords Mul Denominator Bound
-- statement:
--   Definitions and structural lemmas for Finite Adele Tensor Coords Mul Denominator Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAdeleTensorCoordsMulDenominatorBound.lean

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CoordDenom
end GlobalTheory.CoordDenom


