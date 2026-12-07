-- Prove2me | Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:48.373916+00:00
-- url     : https://prove2.me/theorems/5950da7f-5c2c-53d7-a7b0-a5ee420168bc
-- title:
--   GTil
-- statement:
--   Definitions and structural lemmas for GTil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GTil.lean

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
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
namespace GlobalTheory.CompanionTheory.GaussLam
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def gTil (E : Type) [CommRing E] [Algebra F E] (g : F → ℂ) (x : F) : ℂ :=
  g (-x⁻¹) * nsg E (-x) * (((modulus x : ℝ)⁻¹ : ℝ) : ℂ)
def hAvg [MeasurableSpace F] [BorelSpace F] (E : Type) [CommRing E] [Algebra F E]
    (χ : AddChar F Circle) (g : F → ℂ) (t : F) : ℂ :=
  ∫ a, g a * nsg E a * (((modulus a : ℝ)⁻¹ : ℝ) : ℂ) * (χ (-t / a) : ℂ) ∂selfDualMeasure χ
end GlobalTheory.CompanionTheory.GaussLam


