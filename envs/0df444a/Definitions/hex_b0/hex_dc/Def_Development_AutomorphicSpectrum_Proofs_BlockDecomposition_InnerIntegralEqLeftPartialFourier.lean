-- Prove2me | Definitions.hex_b0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourier
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralEqLeftPartialFourier
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:50.648489+00:00
-- url     : https://prove2.me/theorems/b0dc3216-93e0-5ce2-851e-fefb907285d4
-- title:
--   Inner Integral Eq Left Partial Fourier
-- statement:
--   Definitions and structural lemmas for Inner Integral Eq Left Partial Fourier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralEqLeftPartialFourier.lean

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.InnerIntegralLongWeyl
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.InnerIntegralLongWeyl


