-- Prove2me | Definitions.hex_45.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceMulEq
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceMulEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:13:25.31526+00:00
-- url     : https://prove2.me/theorems/45cc0195-6a96-4f2a-a74f-ea41933981fc
-- title:
--   Trace Mul Eq
-- statement:
--   Definitions and structural lemmas for Trace Mul Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceMulEq.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GlobalTheory.AugmentationNilpotent
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
variable {Γ : Type} [Group Γ] (ρ : Representation K Γ V) (H : Subgroup Γ)
def aug : Submodule K (Module.End K V) := Submodule.span K {x | ∃ s ∈ H, x = ρ s - 1}
theorem sub_one_mem {s : Γ} (hs : s ∈ H) : ρ s - 1 ∈ aug ρ H := Submodule.subset_span ⟨s, hs, rfl⟩
theorem aug_mul {x y : Module.End K V} (hx : x ∈ aug ρ H) (hy : y ∈ aug ρ H) :
    x * y ∈ aug ρ H := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    have : (ρ s - 1) * (ρ t - 1) = (ρ (s * t) - 1) - (ρ s - 1) - (ρ t - 1) := by
      rw [map_mul]; noncomm_ring
    rw [this]
    exact sub_mem (sub_mem (sub_one_mem ρ H (mul_mem hs ht)) (sub_one_mem ρ H hs))
      (sub_one_mem ρ H ht)
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | add_right x y z _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | smul_right r x y _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
def augLie : LieSubalgebra K (Module.End K V) :=
  { aug ρ H with
    lie_mem' := fun {x y} hx hy => by
      rw [LieRing.of_associative_ring_bracket]
      exact (aug ρ H).sub_mem (aug_mul ρ H hx hy) (aug_mul ρ H hy hx) }
end GlobalTheory.AugmentationNilpotent


