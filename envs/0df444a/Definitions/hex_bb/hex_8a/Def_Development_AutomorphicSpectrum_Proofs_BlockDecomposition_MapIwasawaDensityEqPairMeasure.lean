-- Prove2me | Definitions.hex_bb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapIwasawaDensityEqPairMeasure
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapIwasawaDensityEqPairMeasure
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:30.53876+00:00
-- url     : https://prove2.me/theorems/bb8ab38e-3cb1-59c3-b2d8-17e17a1fa2b9
-- title:
--   Map Iwasawa Density Eq Pair Measure
-- statement:
--   Definitions and structural lemmas for Map Iwasawa Density Eq Pair Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapIwasawaDensityEqPairMeasure.lean

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_4c.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex
open Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.TateR
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push
def ray (G : (Fin 2 → ℝ) → ENNReal) (x : ℝ) : ENNReal :=
  ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * G ![r * Real.cos x, r * Real.sin x]
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push
end


