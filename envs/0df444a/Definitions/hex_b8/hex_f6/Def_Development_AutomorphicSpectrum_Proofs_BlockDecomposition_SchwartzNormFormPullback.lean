-- Prove2me | Definitions.hex_b8.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:41.489706+00:00
-- url     : https://prove2.me/theorems/b8f68d25-da95-5c5b-9c9f-8a452d683308
-- title:
--   Schwartz Norm Form Pullback
-- statement:
--   Definitions and structural lemmas for Schwartz Norm Form Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzNormFormPullback.lean

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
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
namespace GlobalTheory.CompanionTheory.NormSB
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
section Quadratic
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
end Quadratic
end GlobalTheory.CompanionTheory.NormSB


