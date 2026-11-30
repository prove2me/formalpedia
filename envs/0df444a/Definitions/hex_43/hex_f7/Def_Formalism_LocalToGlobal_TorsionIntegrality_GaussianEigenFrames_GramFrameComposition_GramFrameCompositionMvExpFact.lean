-- Prove2me | Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:48:43.219671+00:00
-- url     : https://prove2.me/theorems/43f7a23c-6e96-4cbd-815b-f989fe1b632c
-- title:
--   Gram Frame Composition Mv Exp Fact
-- statement:
--   Definitions and structural lemmas for Gram Frame Composition Mv Exp Fact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/GramFrameCompositionMvExpFact.lean

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
namespace Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.L2.Th1.G.PairedSquareConstantCoefficients
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace GramFrameCompositionLinFacts
section Alg
variable {K : Type} [Field K]
def diag4 {n ν : Type} (M : n → ν → K) (w : Fin 4 × n) (y : Fin 4 × ν) : K :=
  if w.1 = y.1 then M w.2 y.2 else 0
def quadForm {m : Type} [Fintype m] (q : m → m → K) : MvPowerSeries m K :=
  ∑ x, ∑ y, MvPowerSeries.C (q x y) * MvPowerSeries.X x * MvPowerSeries.X y
variable [CharZero K]
end Alg
end GramFrameCompositionLinFacts
open GramFrameCompositionLinFacts
end Formalism.L2.Th1.GD


