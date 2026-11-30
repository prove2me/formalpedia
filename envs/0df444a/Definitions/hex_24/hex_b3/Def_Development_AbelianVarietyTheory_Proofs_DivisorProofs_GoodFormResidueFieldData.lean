-- Prove2me | Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:47.037026+00:00
-- url     : https://prove2.me/theorems/24b35c1f-406f-5201-b51f-a1dc80531a5a
-- title:
--   Good Form Residue Field Data
-- statement:
--   Definitions and structural lemmas for Good Form Residue Field Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFormResidueFieldData.lean

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SUCong
namespace GlobalTheory.ResGlue
variable {A : Type} [CommRing A]
theorem red_mem {S : Subring A} {ϖ a : A} (h : a ∈ S) :
    red S ϖ a = Ideal.Quotient.mk (piIdeal S ϖ) ⟨a, h⟩ := by
  unfold red; rw [dif_pos h]
theorem red_add' {S : Subring A} {ϖ a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    red S ϖ (a + b) = red S ϖ a + red S ϖ b := by
  rw [red_mem ha, red_mem hb, red_mem (add_mem ha hb), ← map_add]; rfl
theorem red_mul' {S : Subring A} {ϖ a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    red S ϖ (a * b) = red S ϖ a * red S ϖ b := by
  rw [red_mem ha, red_mem hb, red_mem (mul_mem ha hb), ← map_mul]; rfl
theorem red_neg' {S : Subring A} {ϖ a : A} (ha : a ∈ S) :
    red S ϖ (-a) = -red S ϖ a := by
  rw [red_mem ha, red_mem (neg_mem ha), ← map_neg]; rfl
theorem red_one' (S : Subring A) (ϖ : A) : red S ϖ 1 = 1 := by
  rw [red_mem (one_mem S), ← map_one (Ideal.Quotient.mk (piIdeal S ϖ))]; rfl
theorem red_zero' (S : Subring A) (ϖ : A) : red S ϖ 0 = 0 := by
  rw [red_mem (zero_mem S), ← map_zero (Ideal.Quotient.mk (piIdeal S ϖ))]; rfl
def fixRes (S : Subring A) (σ : A →+* A) (ϖ : A) : Subring (Res S ϖ) where
  carrier := {x | ∃ a ∈ S, σ a = a ∧ x = red S ϖ a}
  zero_mem' := ⟨0, zero_mem _, map_zero σ, (red_zero' S ϖ).symm⟩
  one_mem' := ⟨1, one_mem _, map_one σ, (red_one' S ϖ).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, hσa, rfl⟩ ⟨b, hb, hσb, rfl⟩
    exact ⟨a + b, add_mem ha hb, by rw [map_add, hσa, hσb], (red_add' ha hb).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, hσa, rfl⟩ ⟨b, hb, hσb, rfl⟩
    exact ⟨a * b, mul_mem ha hb, by rw [map_mul, hσa, hσb], (red_mul' ha hb).symm⟩
  neg_mem' := by
    rintro _ ⟨a, ha, hσa, rfl⟩
    exact ⟨-a, neg_mem ha, by rw [map_neg, hσa], (red_neg' ha).symm⟩
end GlobalTheory.ResGlue


