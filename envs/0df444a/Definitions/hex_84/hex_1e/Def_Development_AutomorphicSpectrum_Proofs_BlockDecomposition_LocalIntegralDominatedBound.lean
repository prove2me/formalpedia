-- Prove2me | Definitions.hex_84.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:32.513881+00:00
-- url     : https://prove2.me/theorems/841e6164-8d17-5249-b6fe-bfec7c20bb32
-- title:
--   Local Integral Dominated Bound
-- statement:
--   Definitions and structural lemmas for Local Integral Dominated Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def fL (W₂ : GL (Fin 2) F → ℂ) (τ R : ℝ) (a : Fˣ) (g : GL (Fin 2) F) : ENNReal :=
  (box2 R).indicator (fun _ => (1 : ENNReal)) g.val *
    ENNReal.ofReal (‖W₂ (dg2 a 1 * g)‖ * (modulus ((g.val).det) : ℝ) ^ (τ + 1 / 2))
def ballS (R : ℝ) : Set F := {x | (modulus x : ℝ) ≤ R}
def Gset (R B : ℝ) (a : Fˣ) : Set (Fˣ × Fˣ) :=
  {q | (modulus (q.2 : F) : ℝ) ≤ R ∧ (modulus ((q.1 * q.2 : Fˣ) : F) : ℝ) ≤ R ∧
    (modulus ((a * q.1 : Fˣ) : F) : ℝ) ≤ B}
def Gm (τ R B δ : ℝ) (a : Fˣ) (q : Fˣ × Fˣ) : ENNReal :=
  (Gset R B a).indicator (fun q => ENNReal.ofReal ((modulus ((a * q.1 : Fˣ) : F) : ℝ) ^ δ *
    (modulus (q.1 : F) : ℝ) ^ (τ - 1 / 2) * (modulus (q.2 : F) : ℝ) ^ (2 * τ))) q
end D
end GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg


