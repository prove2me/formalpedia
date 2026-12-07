-- Prove2me | Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:16.761404+00:00
-- url     : https://prove2.me/theorems/6c0ab5ed-fec3-5753-82b6-3deab021dfb1
-- title:
--   Gauge
-- statement:
--   Definitions and structural lemmas for Gauge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gauge.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2ZetaUnfolding
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def box2 (R : ℝ) : Set (Matrix (Fin 2) (Fin 2) F) := {A | ∀ i j, (modulus (A i j) : ℝ) ≤ R}
def vbox (R : ℝ) : Set (Fin 2 → F) := {v | ∀ i, (modulus (v i) : ℝ) ≤ R}
def Gauge (W : GL (Fin 2) F → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C B : ℝ, ∀ (a : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2,
    ‖W (dg2 a 1 * k)‖ ≤ C * (modulus (a : F) : ℝ) ^ (1 / 2 - ε) ∧
      (W (dg2 a 1 * k) ≠ 0 → (modulus (a : F) : ℝ) ≤ B)
open Classical in

def mjr (W₁ W₂ : GL (Fin 2) F → ℂ) (τ R : ℝ) (p : Fˣ × Fˣ × GL (Fin 2) F) (g : GL (Fin 2) F) : ENNReal :=
  if g.val ∈ box2 R ∧ e2r (hI p) ∈ vbox R then
    ENNReal.ofReal (‖W₁ (hI p)‖ * ‖W₂ (hI p * g)‖ * (modulus (p.1 : F) : ℝ) ^ (τ - 1) *
      (modulus (p.2.1 : F) : ℝ) ^ (2 * τ) * (modulus ((g.val).det) : ℝ) ^ (τ + 1 / 2))
  else 0
def large₂ (ψ : AddChar F Circle) (W₂ : GL (Fin 2) F → ℂ) (τ R : ℝ) (a : Fˣ) : ENNReal :=
  ∫⁻ g, (box2 R).indicator (fun _ => (1 : ENNReal)) g.val *
    ENNReal.ofReal (‖W₂ (dg2 a 1 * g)‖ * (modulus ((g.val).det) : ℝ) ^ (τ + 1 / 2)) ∂LFS.hG ψ
end D
end GlobalTheory.CompanionTheory.GL2ZetaUnfolding


