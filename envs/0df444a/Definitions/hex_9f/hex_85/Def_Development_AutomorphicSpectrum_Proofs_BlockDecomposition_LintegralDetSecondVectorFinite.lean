-- Prove2me | Definitions.hex_9f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFinite
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:17:36.703003+00:00
-- url     : https://prove2.me/theorems/9f850799-ff0e-5b77-933d-09f00f3ce330
-- title:
--   Lintegral Det Second Vector Finite
-- statement:
--   Definitions and structural lemmas for Lintegral Det Second Vector Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralDetSecondVectorFinite.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Definitions.hex_80.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnModulusPowBall
import Definitions.hex_22.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedRegionDetPowLtTop
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel ENNReal NNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.SingInt
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def Bl (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (R : ℝ) : Set F := {z | (modulus z : ℝ) ≤ R}
def Ib (R : ℝ) (z : F) : ℝ≥0∞ := (Bl F R).indicator 1 z
def Pw (e : ℝ) (z : F) : ℝ≥0∞ := ENNReal.ofReal ((modulus z : ℝ) ^ e)
def fT (R c t : ℝ) : GL (Fin 2) F → ℝ≥0∞ :=
  Set.indicator {g : GL (Fin 2) F | ∀ i j, (modulus (g.val i j) : ℝ) ≤ R}
    (fun g => ENNReal.ofReal ((modulus (g.val).det : ℝ) ^ c * mx (e2r g) ^ (-t)))
end D
end GlobalTheory.CompanionTheory.SingInt


