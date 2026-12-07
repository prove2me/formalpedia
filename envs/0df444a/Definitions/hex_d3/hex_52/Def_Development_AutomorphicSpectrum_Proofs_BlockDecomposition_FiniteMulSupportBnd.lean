-- Prove2me | Definitions.hex_d3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMulSupportBnd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:50.828481+00:00
-- url     : https://prove2.me/theorems/d3526e74-26a2-5afc-9643-eebe7c41da89
-- title:
--   Finite Mul Support Bnd
-- statement:
--   Definitions and structural lemmas for Finite Mul Support Bnd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMulSupportBnd.lean

import Mathlib
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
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
open scoped NumberField.AdeleRing ValuativeRel
namespace GlobalTheory.CompanionTheory.GaugeSpan
open Ad3 Ad3.GP
def bnd (y : FiniteAdeleRing (𝓞 ℚ) ℚ) : ℝ := ∏ᶠ v : Pl, max ‖y v‖ 1
def GaugeAt (W : G3 → ℂ) (Ω : Set (FiniteAdeleRing (𝓞 ℚ) ℚ)) (T : ℕ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ a b : (𝔸[ℚ])ˣ,
    ∀ k ∈ (Reduction.maxCompact : Subgroup G3), ∀ w : InfinitePlace ℚ,
      ‖W (dg (a * b) b 1 * k)‖ ≤ C / ((IdeleGroup.ideleModule ℚ a : ℝ) * IdeleGroup.ideleModule ℚ b) ^ T /
        ((1 + ‖(a : 𝔸[ℚ]).1 w‖) * (1 + ‖(b : 𝔸[ℚ]).1 w‖)) ^ N ∧
      (W (dg (a * b) b 1 * k) ≠ 0 → (a : 𝔸[ℚ]).2 ∈ Ω ∧ (b : 𝔸[ℚ]).2 ∈ Ω)
end GlobalTheory.CompanionTheory.GaugeSpan


