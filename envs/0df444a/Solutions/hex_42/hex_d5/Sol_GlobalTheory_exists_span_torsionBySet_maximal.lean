-- Prove2me | solution 1 for GlobalTheory.exists_span_torsionBySet_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:50:11.317832+00:00
-- url     : https://prove2.me/submissions/1f217612-24c2-4f25-943b-7089515841d7

import Mathlib
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (F : Type) [Field F] [NumberField F] (M : Type)
    [AddCommGroup M] [Module (𝓞 F) M] (w0 : Ideal (𝓞 F)) (h : ℕ) (hmax : w0.IsMaximal)
    (hne : w0 ≠ ⊥)
    (hc : Nat.card (Submodule.torsionBySet (𝓞 F) M (w0 : Set (𝓞 F))) = Nat.card (𝓞 F ⧸ w0) ^ h) :
    ∃ e : Fin h → M, (∀ i, ∀ c ∈ w0, c • e i = 0) ∧
      ∀ g : M, (∀ c ∈ w0, c • g = 0) → ∃ u : Fin h → 𝓞 F, g = ∑ i, u i • e i := by
  set T := Submodule.torsionBySet (𝓞 F) M (w0 : Set (𝓞 F)) with hT
  haveI : Finite (𝓞 F ⧸ w0) := Ideal.finiteQuotientOfFreeOfNeBot w0 hne
  haveI : Nontrivial (𝓞 F ⧸ w0) := Ideal.Quotient.nontrivial_iff.mpr hmax.ne_top
  have hq : 2 ≤ Nat.card (𝓞 F ⧸ w0) := Finite.one_lt_card
  haveI : Finite T := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  letI : Field (𝓞 F ⧸ w0) := Ideal.Quotient.field w0
  haveI : Module.Finite (𝓞 F ⧸ w0) T := Module.Finite.of_finite
  letI := Fintype.ofFinite (𝓞 F ⧸ w0)
  letI := Fintype.ofFinite T
  have hrank : Module.finrank (𝓞 F ⧸ w0) T = h := by
    have := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ w0) (V := T)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hc] at this
    exact (Nat.pow_right_injective hq this).symm
  let b := Module.finBasisOfFinrankEq (𝓞 F ⧸ w0) T hrank
  have mem : ∀ g : M, g ∈ T ↔ ∀ c ∈ w0, c • g = 0 := by
    intro g; simp only [hT, Submodule.mem_torsionBySet_iff, Subtype.forall, SetLike.mem_coe]
  refine ⟨fun i => (b i : M), fun i => (mem _).1 (b i).2, fun g hg => ?_⟩
  choose u hu using fun i => Ideal.Quotient.mk_surjective (b.repr ⟨g, (mem g).2 hg⟩ i)
  refine ⟨u, ?_⟩
  have hsum := b.sum_repr ⟨g, (mem g).2 hg⟩
  have := congrArg (fun x : T => (x : M)) hsum
  simp only [Submodule.coe_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hu i]
  first
    | (rw [Submodule.torsionBySet.mk_smul]; rfl)
    | (rw [Module.IsTorsionBySet.mk_smul]; rfl)
    | rfl
end GlobalTheory
