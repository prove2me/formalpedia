-- Prove2me | Definitions.hex_3a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemSpanTranslatesOfFixedLattice
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemSpanTranslatesOfFixedLattice
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:40:20.457414+00:00
-- url     : https://prove2.me/theorems/3abeb460-44b9-4cfc-90f4-5872985bdde6
-- title:
--   Mem Span Translates Of Fixed Lattice
-- statement:
--   Definitions and structural lemmas for Mem Span Translates Of Fixed Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemSpanTranslatesOfFixedLattice.lean

import Mathlib
import Definitions.hex_57.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LinearIndependentWave
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FourierSpan
variable {G : Type} [AddCommGroup G]
def annihIn (χ : G → G → ℂ) (hχ : GlobalTheory.PlaceModel.IsBichar χ) (Yh L : AddSubgroup G) : AddSubgroup G where
  carrier := {y | y ∈ Yh ∧ ∀ x ∈ L, χ x y = 1}
  add_mem' := fun {a b} ha hb => ⟨Yh.add_mem ha.1 hb.1, fun x hx => by rw [hχ.right, ha.2 x hx, hb.2 x hx, one_mul]⟩
  zero_mem' := ⟨Yh.zero_mem, fun x _ => hχ.zero_right x⟩
  neg_mem' := fun {a} ha => ⟨Yh.neg_mem ha.1, fun x hx => by
    have e : χ x (-a) * χ x a = 1 := by rw [← hχ.right, neg_add_cancel, hχ.zero_right]
    rwa [ha.2 x hx, mul_one] at e⟩
end GlobalTheory.FourierSpan


