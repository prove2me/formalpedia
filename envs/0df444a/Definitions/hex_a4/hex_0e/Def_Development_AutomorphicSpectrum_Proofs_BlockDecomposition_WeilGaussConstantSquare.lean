-- Prove2me | Definitions.hex_a4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquare
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:36.423915+00:00
-- url     : https://prove2.me/theorems/a40ed258-fa83-5378-a73b-a4da56876150
-- title:
--   Weil Gauss Constant Square
-- statement:
--   Definitions and structural lemmas for Weil Gauss Constant Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantSquare.lean

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.GaussLam.Left
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
end GlobalTheory.CompanionTheory.GaussLam.Left


