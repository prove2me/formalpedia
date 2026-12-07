-- Prove2me | Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnLowerZetaIntegrand
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:05.187688+00:00
-- url     : https://prove2.me/theorems/9d783158-a4e7-5c70-b20f-4296eff9a1cf
-- title:
--   Integrable On Lower Zeta Integrand
-- statement:
--   Definitions and structural lemmas for Integrable On Lower Zeta Integrand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnLowerZetaIntegrand.lean

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSZeta
def dyShell (n : ℕ) : Set ℝ := {x | x * 2 ^ n ∈ Set.Ico (1 : ℝ) 2}
def lowW (H : G2 → ℂ) (σ : ℝ) (g : G2) : ℝ≥0∞ := ‖H g‖ₑ * ENNReal.ofReal (Dt g ^ σ)
def lowS (H : G2 → ℂ) (σ : ℝ) (n : ℕ) : G2 → ℝ≥0∞ := Set.indicator {g | Dt g ∈ dyShell n} (lowW H σ)
end GlobalTheory.CompanionTheory.RSZeta


