-- Prove2me | Definitions.hex_b4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumLeOfLatticeCoordsQuadraticDecay
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TsumLeOfLatticeCoordsQuadraticDecay
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T13:41:08.845554+00:00
-- url     : https://prove2.me/theorems/b4eaabbe-bc09-533f-b6ca-24c9d91d2d71
-- title:
--   Tsum Le Of Lattice Coords Quadratic Decay
-- statement:
--   Definitions and structural lemmas for Tsum Le Of Lattice Coords Quadratic Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TsumLeOfLatticeCoordsQuadraticDecay.lean

import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped ENNReal
namespace GlobalTheory.TwBoundFour
def wt (N : ℕ) (c : ℤ) : ℝ≥0∞ := ENNReal.ofReal (1 / (1 + ((c : ℝ) / N) ^ 2))
end GlobalTheory.TwBoundFour


