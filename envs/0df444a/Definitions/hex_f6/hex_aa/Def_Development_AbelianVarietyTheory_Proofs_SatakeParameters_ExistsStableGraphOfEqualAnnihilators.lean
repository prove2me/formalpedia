-- Prove2me | Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:39:12.194301+00:00
-- url     : https://prove2.me/theorems/f6aa6d2f-7ecf-58a5-8f20-2dc0c23a4517
-- title:
--   Exists Stable Graph Of Equal Annihilators
-- statement:
--   Definitions and structural lemmas for Exists Stable Graph Of Equal Annihilators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsStableGraphOfEqualAnnihilators.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
namespace GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
def Stab (C : ι → Subalgebra ℂ (Module.End ℂ V)) (U : Submodule ℂ V) : Prop :=
  ∀ v, ∀ c ∈ C v, ∀ x ∈ U, c x ∈ U
def Comm (C : ι → Subalgebra ℂ (Module.End ℂ V)) (U : Submodule ℂ V) : Prop :=
  ∀ v w, v ≠ w → ∀ c ∈ C v, ∀ d ∈ C w, ∀ x ∈ U, c (d x) = d (c x)
def Irr (C : ι → Subalgebra ℂ (Module.End ℂ V)) (U : Submodule ℂ V) : Prop :=
  ∀ Y ≤ U, Stab C Y → Y = ⊥ ∨ Y = U
def Kills (c : Module.End ℂ V) (U : Submodule ℂ V) : Prop := ∀ x ∈ U, c x = 0
def Graph (C : ι → Subalgebra ℂ (Module.End ℂ V)) (U₁ U₂ : Submodule ℂ V)
    (X : Submodule ℂ (V × V)) : Prop :=
  X ≠ ⊥ ∧ (∀ z ∈ X, z.1 ∈ U₁ ∧ z.2 ∈ U₂) ∧ (∀ v, ∀ c ∈ C v, ∀ z ∈ X, (c z.1, c z.2) ∈ X) ∧
    (∀ u, ((0 : V), u) ∈ X → u = 0) ∧ (∀ u, (u, (0 : V)) ∈ X → u = 0)
open Classical in

noncomputable def drop (C : ι → Subalgebra ℂ (Module.End ℂ V)) (v : ι) :
    ι → Subalgebra ℂ (Module.End ℂ V) :=
  fun w => if w = v then ⊥ else C w
def orbSpan (C : ι → Subalgebra ℂ (Module.End ℂ V)) (v : ι) (Y : Submodule ℂ V) :
    Submodule ℂ V :=
  Submodule.span ℂ {x | ∃ a ∈ C v, ∃ y ∈ Y, a y = x}
end GlobalTheory.CommDet


