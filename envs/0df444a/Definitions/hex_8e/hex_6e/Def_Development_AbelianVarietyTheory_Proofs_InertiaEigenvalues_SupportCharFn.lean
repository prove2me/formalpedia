-- Prove2me | Definitions.hex_8e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportCharFn
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportCharFn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:45:58.296328+00:00
-- url     : https://prove2.me/theorems/8e6ef5e2-f6bf-416a-876d-d6cda275ac25
-- title:
--   Support Char Fn
-- statement:
--   Definitions and structural lemmas for Support Char Fn, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupportCharFn.lean

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep
open scoped Classical
namespace GlobalTheory.KTypeTest
variable {G : Type} [Group G] (K : Subgroup G) {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
def charFn (σ : Representation ℂ K U) (g : G) : ℂ :=
  if hg : g ∈ K then starRingEnd ℂ (LinearMap.trace ℂ U (σ ⟨g, hg⟩)) else 0
def IsKMap (σ : Representation ℂ K U) (ρ : Representation ℂ G V) (f : U →ₗ[ℂ] V) : Prop :=
  ∀ κ : K, f ∘ₗ σ κ = ρ κ ∘ₗ f
end GlobalTheory.KTypeTest


