-- Prove2me | Definitions.hex_fe.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralOfContinuousUncurry
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralOfContinuousUncurry
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:15:34.221638+00:00
-- url     : https://prove2.me/theorems/fe65c6d0-6df8-5451-bc01-48a83a2e3798
-- title:
--   Continuous Set Integral Of Continuous Uncurry
-- statement:
--   Definitions and structural lemmas for Continuous Set Integral Of Continuous Uncurry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSetIntegralOfContinuousUncurry.lean

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_RankOneEisenstein_Theta2Integral
import Definitions.hex_83.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.EisRk1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Adele2 GroundTheory.Automorphic.GodementSection IdeleGroup
namespace GlobalTheory.CompanionTheory.EisRk1Theta
variable {K : Type*} [Field K] [NumberField K]
noncomputable def translatedIntegrand (w : InfinitePlace K) (Φ : (Fin 2 → 𝔸[K]) → ℂ)
    (μ : HeckeCharacter K) (p : {r : ℝ // 0 < r} × GL (Fin 2) 𝔸[K]) (u : normOneSubgroup K) : ℂ :=
  theta2 Φ (scal (moduleSection w p.1 * (u : IdeleGroup K)) * p.2) *
    (μ.toIdele (u : IdeleGroup K) : ℂ)
end GlobalTheory.CompanionTheory.EisRk1Theta


