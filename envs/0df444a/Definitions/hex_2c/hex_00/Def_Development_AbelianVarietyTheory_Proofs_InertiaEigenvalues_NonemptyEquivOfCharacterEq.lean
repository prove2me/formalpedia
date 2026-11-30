-- Prove2me | Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfCharacterEq
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfCharacterEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:36:57.983953+00:00
-- url     : https://prove2.me/theorems/2c004d52-80f9-5f55-8cb4-d67075b01515
-- title:
--   Nonempty Equiv Of Character Eq
-- statement:
--   Definitions and structural lemmas for Nonempty Equiv Of Character Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivOfCharacterEq.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CharacterDetermines
open Representation Module
variable {G V W V' W' : Type} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
noncomputable def prodEquivOfIsCompl {ρ : Representation ℂ G V} (p q : Subrepresentation ρ)
    (h : IsCompl p.toSubmodule q.toSubmodule) :
    (p.toRepresentation.prod q.toRepresentation).Equiv ρ :=
  Representation.Equiv.mk (Submodule.prodEquivOfIsCompl _ _ h) fun g => by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    simp [Representation.prod, Subrepresentation.toRepresentation]
noncomputable def prodCongr {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {ρ' : Representation ℂ G V'} {σ' : Representation ℂ G W'}
    (e : ρ.Equiv σ) (e' : ρ'.Equiv σ') : (ρ.prod ρ').Equiv (σ.prod σ') :=
  Representation.Equiv.mk (e.toLinearEquiv.prodCongr e'.toLinearEquiv) fun g => by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    refine Prod.ext ?_ ?_
    · exact e.toIntertwiningMap.isIntertwining _ _ g a
    · exact e'.toIntertwiningMap.isIntertwining _ _ g b
end GlobalTheory.CharacterDetermines


