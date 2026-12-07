-- Prove2me | Definitions.hex_22.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedRegionDetPowLtTop
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralBoundedRegionDetPowLtTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:54:09.02655+00:00
-- url     : https://prove2.me/theorems/226492fb-fea0-50b1-aac3-ba3acf13326b
-- title:
--   Lintegral Bounded Region Det Pow Lt Top
-- statement:
--   Definitions and structural lemmas for Lintegral Bounded Region Det Pow Lt Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralBoundedRegionDetPowLtTop.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Definitions.hex_80.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnModulusPowBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
namespace GlobalTheory.CompanionTheory.GLFinVol
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def Tset (c B : ℝ) : Set (GL (Fin 2) F) :=
  {g | (∀ j, (modulus (g.val 0 j / (g.val).det) : ℝ) ≤ c ∧ (modulus (g.val 1 j) : ℝ) ≤ c) ∧
    (modulus (g.val).det : ℝ) ≤ B}
def Qset (c : ℝ) : Set (GL (Fin 2) F) :=
  {g | modulus (g.val).det = 1 ∧ ∀ i j, (modulus (g.val i j) : ℝ) ≤ c}
def Vset (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Set F := {y | y - 1 ∈ valBall F 1}
section Meas
variable [MeasurableSpace F] [BorelSpace F]
def Aint (μ : Measure F) (B e : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, {y : F | (modulus y : ℝ) ≤ B}.indicator
    (fun y => ENNReal.ofReal ((modulus y : ℝ) ^ (e - 1))) y ∂μ
end Meas
end GlobalTheory.CompanionTheory.GLFinVol


