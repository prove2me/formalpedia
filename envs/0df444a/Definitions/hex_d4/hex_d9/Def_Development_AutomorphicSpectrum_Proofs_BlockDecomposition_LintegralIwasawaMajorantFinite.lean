-- Prove2me | Definitions.hex_d4.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFinite
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralIwasawaMajorantFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:26:56.10549+00:00
-- url     : https://prove2.me/theorems/d4d9681b-15ac-5a02-a07f-15e2db91a303
-- title:
--   Lintegral Iwasawa Majorant Finite
-- statement:
--   Definitions and structural lemmas for Lintegral Iwasawa Majorant Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralIwasawaMajorantFinite.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_be.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaIntegralRightTranslateInvariantStatement
import Definitions.hex_cb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralDetSecondVectorFiniteStatement
import Definitions.hex_61.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedModulusPowerFiniteStatement
import Definitions.hex_34.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBounded
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.ZetaIntegralBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def Af (B e : ℝ) (a : Fˣ) : ENNReal :=
  Set.indicator {a : Fˣ | (modulus (a : F) : ℝ) ≤ B} (fun a => ENNReal.ofReal ((modulus (a : F) : ℝ) ^ e)) a
def ball2 (R : ℝ) : Set (GL (Fin 2) F) := {g | ∀ i j, (modulus (g.val i j) : ℝ) ≤ R}
def Ck (R ε : ℝ) (g k : GL (Fin 2) F) : ENNReal :=
  Set.indicator (ball2 R) (fun g => ENNReal.ofReal
    (((modulus (g.val).det : ℝ) / mx (e2r (k * g)) ^ 2) ^ (1 / 2 - ε))) g
end GlobalTheory.CompanionTheory.ZetaIntegralBound


