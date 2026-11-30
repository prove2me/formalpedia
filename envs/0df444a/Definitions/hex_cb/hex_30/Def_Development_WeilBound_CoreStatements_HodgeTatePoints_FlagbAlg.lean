-- Prove2me | Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:26:14.272976+00:00
-- url     : https://prove2.me/theorems/cb309563-d9ef-532e-a7bf-ce9477c117ae
-- title:
--   Flagb Alg
-- statement:
--   Definitions and structural lemmas for Flagb Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FlagbAlg.lean

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
section Glue
variable {A Ω W : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup W] [Module Ω W] [Module A W]
  [IsScalarTower A Ω W]
end Glue
section Frames
variable {o Ω L : Type} [CommRing o] [Field Ω] [Algebra o Ω] {A : Subalgebra o Ω} [AddCommGroup L] [Module Ω L]
def LocFrame (m : Ideal A) (P : L →ₗ[Ω] L) {r : ℕ} (b₀ : Fin r → L) (N : Submodule A (Module.Dual Ω L)) (d : Ω)
    (g : Fin r → Ω) : Prop :=
  ∃ R : Subring Ω, (∀ x ∈ R, ∃ s ∉ m, ∃ a : A, algebraMap A Ω s * x = algebraMap A Ω a) ∧
    ∃ b : Fin r → L, LinearIndependent Ω b ∧ (∀ i, flagStep Ω b i = flagStep Ω b₀ i) ∧
      (∀ i : Fin r, ∃ τ : Ω, b i - τ • b₀ i ∈ flagStep Ω b₀ i ∧ τ / g i ∈ R ∧ g i / τ ∈ R ∧ τ ≠ 0) ∧
      (∀ w ∈ N, ∀ i, d * w (b i) ∈ R) ∧
      ∀ w : Module.Dual Ω L, w ∘ₗ P = w → (∀ i, d * w (b i) ∈ R) → ∃ s ∉ m, s • w ∈ N
end Frames
end PositivityTheory.HtPt.Flagb


