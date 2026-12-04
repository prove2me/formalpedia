-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.grCard_le_of_noReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:21:27.198508+00:00
-- url     : https://prove2.me/submissions/88bd68dc-3aa6-48cc-a0a3-657770f59efb

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_bc.hex_b5.Def_Formalism_UnipotentAdelicQuotients_ClassNumberQuad
import Definitions.hex_37.hex_c4.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_TotallyComplexOfNoReal
import Theorems.hex_c6.hex_15.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_exists_inv_mod
import Theorems.hex_1f.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_exists_rel_of_class
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes NumberField
variable {K0 : Type} [Field K0] [NumberField K0]
namespace Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
theorem _root_.solution (hE : IsEmpty (K0 →+* ℝ)) (qq : Ideal (𝓞 K0)) (hqq : qq ≠ ⊥) :
    Nat.card (RayCls K0 qq) ≤ classNumber K0 * Ideal.absNorm qq ∧ 0 < Nat.card (RayCls K0 qq) := by
  classical
  have htop : CoprimeTo K0 qq ⊤ := ⟨top_ne_bot, top_sup_eq qq⟩
  have hne : Nonempty {I : Ideal (𝓞 K0) // CoprimeTo K0 qq I} := ⟨⟨⊤, htop⟩⟩
  let cls : {I : Ideal (𝓞 K0) // CoprimeTo K0 qq I} → ClassGroup (𝓞 K0) := fun I =>
    ClassGroup.mk0 ⟨I.1, mem_nonZeroDivisors_of_ne_zero (by rw [Ne, Ideal.zero_eq_bot]; exact I.2.1)⟩
  let rep : ClassGroup (𝓞 K0) → {I : Ideal (𝓞 K0) // CoprimeTo K0 qq I} := fun C =>
    Classical.epsilon (fun J => cls J = C)
  have hrep : ∀ I, cls (rep (cls I)) = cls I := fun I =>
    Classical.epsilon_spec (p := fun J => cls J = cls I) ⟨I, rfl⟩
  have hex : ∀ I : {I : Ideal (𝓞 K0) // CoprimeTo K0 qq I}, ∃ a b : 𝓞 K0, a ≠ 0 ∧ b ≠ 0 ∧ b - 1 ∈ qq ∧
      Ideal.span {a} ⊔ qq = ⊤ ∧ Ideal.span {a} * I.1 = Ideal.span {b} * (rep (cls I)).1 := by
    intro I
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 (hrep I).symm
    exact exists_rel_of_class qq I.1 _ I.2 (rep (cls I)).2 x y hx hy hxy
  choose a b ha0 hb0 hb1 haq hab using hex
  let F : {I : Ideal (𝓞 K0) // CoprimeTo K0 qq I} → ClassGroup (𝓞 K0) × (𝓞 K0 ⧸ qq) := fun I =>
    (cls I, Ideal.Quotient.mk qq (a I))
  have hF : ∀ I J, F I = F J → RayRel K0 qq I.1 J.1 := by
    intro I J h
    have hc : cls I = cls J := congrArg Prod.fst h
    have ha : a I - a J ∈ qq := Ideal.Quotient.eq.1 (congrArg Prod.snd h)
    have hrIJ : rep (cls I) = rep (cls J) := by rw [hc]
    obtain ⟨c, hc0, hc1⟩ := exists_inv_mod qq (a I) (haq I)
    refine ⟨c * a I * b J, c * a J * b I, mul_ne_zero (mul_ne_zero hc0 (ha0 I)) (hb0 J),
      mul_ne_zero (mul_ne_zero hc0 (ha0 J)) (hb0 I), ?_, ?_, fun σ => by have := hE; exact isEmptyElim σ, ?_⟩
    · have : c * a I * b J - 1 = c * a I * (b J - 1) + (c * a I - 1) := by ring
      rw [this]
      exact qq.add_mem (qq.mul_mem_left _ (hb1 J)) hc1
    · have : c * a J * b I - 1 = c * b I * (-(a I - a J)) + c * a I * (b I - 1) + (c * a I - 1) := by ring
      rw [this]
      exact qq.add_mem (qq.add_mem (qq.mul_mem_left _ (qq.neg_mem ha)) (qq.mul_mem_left _ (hb1 I))) hc1
    · have e1 := hab I
      have e2 := hab J
      rw [hrIJ] at e1
      calc Ideal.span {c * a I * b J} * I.1
          = Ideal.span {c} * Ideal.span {b J} * (Ideal.span {a I} * I.1) := by
            rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]; ring
        _ = Ideal.span {c} * Ideal.span {b J} * (Ideal.span {b I} * (rep (cls J)).1) := by rw [e1]
        _ = Ideal.span {c} * Ideal.span {b I} * (Ideal.span {b J} * (rep (cls J)).1) := by ring
        _ = Ideal.span {c} * Ideal.span {b I} * (Ideal.span {a J} * J.1) := by rw [e2]
        _ = Ideal.span {c * a J * b I} * J.1 := by
            rw [← Ideal.span_singleton_mul_span_singleton (c * a J), ← Ideal.span_singleton_mul_span_singleton c]
            ring
  let G : RayCls K0 qq → ClassGroup (𝓞 K0) × (𝓞 K0 ⧸ qq) := fun R => F (Quot.out R)
  have hG : Function.Injective G := by
    intro R R' h
    rw [← Quot.out_eq R, ← Quot.out_eq R']
    exact Quot.sound (hF _ _ h)
  have hN : Nat.card (𝓞 K0 ⧸ qq) = Ideal.absNorm qq := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hN0 : Ideal.absNorm qq ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact hqq
  have : Finite (𝓞 K0 ⧸ qq) := Nat.finite_of_card_ne_zero (hN ▸ hN0)
  have : Finite (RayCls K0 qq) := Finite.of_injective G hG
  have : Nonempty (RayCls K0 qq) := ⟨Quot.mk _ ⟨⊤, htop⟩⟩
  refine ⟨?_, Nat.card_pos⟩
  have hle := Nat.card_le_card_of_injective G hG
  rw [Nat.card_prod, hN] at hle
  rw [classNumber, ← Nat.card_eq_fintype_card]
  exact hle
end Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
