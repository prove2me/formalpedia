-- Prove2me | Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:39.293365+00:00
-- url     : https://prove2.me/theorems/e8161680-2ff7-538a-9d0e-f87852bb1fd9
-- title:
--   Godement Jacquet Minus Two
-- statement:
--   Definitions and structural lemmas for Godement Jacquet Minus Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
namespace GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
section Core
variable (ν : Measure F) [ν.IsAddHaarMeasure]
end Core
section Core2
variable (ν : Measure F) [ν.IsAddHaarMeasure]
def Pc (K : F × F × F × F → ℝ≥0∞) (A B y t : F) : ℝ≥0∞ :=
  if B = 0 ∨ y = 0 then 0 else
    (((modulus y)⁻¹ : ℝ≥0) : ℝ≥0∞) * K (A, B, -(t * A / y) - y / B, -(t * B / y))
def Qc (K : F × F × F × F → ℝ≥0∞) (u v t y : F) : ℝ≥0∞ :=
  if v = 0 ∨ y = 0 then 0 else
    (modulus y : ℝ≥0∞) * K (y * u, y * v, -(t * u) - 1 / v, -(t * v))
end Core2
def mat4 (p : F × F × F × F) : Fin 2 × Fin 2 → F :=
  fun ij => !![p.1, p.2.1; p.2.2.1, p.2.2.2] ij.1 ij.2
def dens (g : GL (Fin 2) F) : ℝ≥0∞ := (((modulus (g.val).det ^ 2)⁻¹ : ℝ≥0) : ℝ≥0∞)
def Hf (f : GL (Fin 2) F → ℝ≥0∞) : (Fin 2 × Fin 2 → F) → ℝ≥0∞ :=
  Function.extend (Measures.glChart F 2).toFun (fun g => dens g * f g) 0
end GlobalTheory.CompanionTheory.GL2Coordinates


