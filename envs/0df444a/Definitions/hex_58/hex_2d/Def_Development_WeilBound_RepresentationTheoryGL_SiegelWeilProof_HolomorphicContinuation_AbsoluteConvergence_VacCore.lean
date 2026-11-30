-- Prove2me | Definitions.hex_58.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacCore
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T03:07:02.554912+00:00
-- url     : https://prove2.me/theorems/582d70cf-7e27-5230-99fb-713f72a99aa2
-- title:
--   Vac Core
-- statement:
--   Definitions and structural lemmas for Vac Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/VacCore.lean

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
def ehat {G : Type} (E : ℂ → G → ℂ) (s₀ : ℂ) : ℕ → ℂ → G → ℂ
  | 0 => E
  | j + 1 => fun z g => dslope (fun w => ehat E s₀ j w g) s₀ z
section Core
variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] (hDS : DslopeFam) (Γ : Subgroup G)
  (Λ : Set ((G → ℂ) → ℂ)) (T : (G → ℂ) → G → ℂ) (I1 : G → ℂ) (s₀ : ℂ) (B : Set ℂ) (hB : IsOpen B) (hs : s₀ ∈ B)
  (E : ℂ → G → ℂ) (cz : ℂ → ℂ) (k₀ : ℕ) (d1 : ℂ → ℂ)
def PJ (j : ℕ) : Prop :=
  ContinuousOn (fun y : ℂ × G => ehat E s₀ j y.1 y.2) (B ×ˢ univ) ∧ (∀ g, DifferentiableOn ℂ (ehat E s₀ j · g) B) ∧
    (∀ z ∈ B, ∀ g, E z g = (z - s₀) ^ j * ehat E s₀ j z g) ∧
    (∀ z ∈ B, ∀ γ ∈ Γ, ∀ g, ehat E s₀ j z (γ * g) = ehat E s₀ j z g) ∧
    ∀ z ∈ B, ∀ g, T (ehat E s₀ j z) g = cz (z - s₀) * ehat E s₀ j z g
end Core
end PositivityTheory.Rg.Sw.AbsSt.Vac


