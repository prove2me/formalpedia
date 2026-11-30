-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.card_quotient_le_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:44.783401+00:00
-- url     : https://prove2.me/submissions/8e219e7a-9c1b-4d85-8262-c1f0a3a4e94c

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {T : Type*} (s : Finset T) (R : G → T → Prop)
    (hex : ∀ P, P ∉ H → ∃ t ∈ s, R P t)
    (hinj : ∀ P Q t, P ∉ H → Q ∉ H → R P t → R Q t → P - Q ∈ H) :
    Finite (G ⧸ H) ∧ Nat.card (G ⧸ H) ≤ s.card + 1 := by
  classical
  let f : G ⧸ H → Option s := fun q =>
    if h : q.out ∈ H then none else some ⟨(hex _ h).choose, (hex _ h).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ e
    by_cases h₁ : q₁.out ∈ H <;> by_cases h₂ : q₂.out ∈ H <;> simp only [f, h₁, h₂, dif_pos,
      dif_neg, not_false_eq_true, reduceCtorEq, Option.some.injEq, Subtype.mk.injEq] at e
    · rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂,
        (QuotientAddGroup.eq_zero_iff _).2 h₁, (QuotientAddGroup.eq_zero_iff _).2 h₂]
    · have hR₁ := (hex _ h₁).choose_spec.2
      have hR₂ := (hex _ h₂).choose_spec.2
      rw [e] at hR₁
      have := hinj _ _ _ h₁ h₂ hR₁ hR₂
      rw [← QuotientAddGroup.out_eq' q₁, ← QuotientAddGroup.out_eq' q₂, QuotientAddGroup.eq]
      have h' := H.neg_mem this
      rwa [neg_sub, sub_eq_neg_add] at h'
  have : Finite (G ⧸ H) := Finite.of_injective f hf
  refine ⟨this, ?_⟩
  calc Nat.card (G ⧸ H) ≤ Nat.card (Option s) := Nat.card_le_card_of_injective f hf
    _ = s.card + 1 := by simp
end GroundTheory.Arith.Abelian
