-- Prove2me | Definitions.hex_07.hex_a4.Def_MTightCornerChenFreezeSupports
-- name    : MTightCornerChenFreezeSupports
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:41:14.724653+00:00
-- url     : https://prove2.me/theorems/07a40082-a397-5b65-8ead-8084407fdbfa
-- title:
--   Matroid prophet module Submission.TightCorner.ChenFreezeSupports
-- statement:
--   Module `Submission.TightCorner.ChenFreezeSupports` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenFreezeSupports.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_fa.hex_5a.Def_MTightCornerRetainedReconstruction
import Definitions.hex_5f.hex_3d.Def_MTightCornerPairedPivotAffine
import Definitions.hex_58.hex_4d.Def_MOAIProbabilityMatroidProphetPivotsReindex

/-! Freeze the supports one stream at a time. In Chen's actual layouts the old
and movable types in the two streams have different cardinalities. No padding
(or new real variable) is needed to combine the resulting affine functions. -/

namespace TightCorner
open Set OAI.MatroidProphet.Pivots
open scoped BigOperators

theorem chen_kept_reindex {α U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (M : Matroid α) (label : U → α) (t : U → ℕ)
    (e : V ≃ U) (v : V) :
    v ∈ keptOccurrences M (label ∘ e) (t ∘ e) ↔ e v ∈ keptOccurrences M label t := by
  classical
  have he : (label ∘ e) '' {p | (t ∘ e) p < (t ∘ e) v} =
      label '' {p | t p < t (e v)} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e.symm p, by simpa using hp, by simp⟩
  simp only [keptOccurrences, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he]
  rfl

/-- Greedy contraction reconstruction for arbitrary finite occurrence types. -/
theorem chen_kept_eq_of_fixed_movable {α O A : Type*} [Fintype α] [Fintype O]
    [LinearOrder O] [Fintype A] [DecidableEq A]
    (M : Matroid α) (fallback : α) (old : O → α) (mov : A → α)
    (t u : O ⊕ A → ℕ) (hground : ∀ o, Sum.elim old mov o ∈ M.E)
    (hti : Function.Injective t) (hui : Function.Injective u)
    (hto : StrictMono (fun o => t (.inl o))) (huo : StrictMono (fun o => u (.inl o)))
    (hkeep : ∀ a, Sum.inr a ∈ keptOccurrences M (Sum.elim old mov) t ↔
      Sum.inr a ∈ keptOccurrences M (Sum.elim old mov) u) :
    keptOccurrences M (Sum.elim old mov) t = keptOccurrences M (Sum.elim old mov) u := by
  classical
  let r := Fintype.card O
  let q := Fintype.card A
  let eO := Fintype.orderIsoFinOfCardEq O (rfl : Fintype.card O = r)
  let eA := (Fintype.equivFin A).symm
  let e : Occurrence r q ≃ O ⊕ A := Equiv.sumCongr eO.toEquiv eA
  let b : ℕ → α := fun k => if hk : k < r then old (eO ⟨k, hk⟩) else fallback
  let a : Fin q → α := mov ∘ eA
  let label : O ⊕ A → α := Sum.elim old mov
  have he : occurrenceLabel b a = label ∘ e := by
    funext o
    cases o <;> simp [occurrenceLabel, e, label, b, a]
  have hr (v : Occurrence r q) (time : O ⊕ A → ℕ) :
      v ∈ retained M b a (time ∘ e) ↔ e v ∈ keptOccurrences M label time := by
    change v ∈ keptOccurrences M (occurrenceLabel b a) (time ∘ e) ↔ _
    rw [he]
    exact chen_kept_reindex M label time e v
  have hgm (v : Occurrence r q) : occurrenceLabel b a v ∈ M.E := by
    rw [he]
    exact hground (e v)
  have hmm (j : Fin q) : Sum.inr j ∈ retained M b a (t ∘ e) ↔
      Sum.inr j ∈ retained M b a (u ∘ e) :=
    (hr (.inr j) t).trans ((hkeep (eA j)).trans (hr (.inr j) u).symm)
  have hoo := retained_old_eq_of_movable_eq M b a (t ∘ e) (u ∘ e) hgm hgm
    (hti.comp e.injective) (hui.comp e.injective)
    (fun i j hij => hto (eO.strictMono hij)) (fun i j hij => huo (eO.strictMono hij)) hmm
  ext o
  obtain ⟨v, rfl⟩ := e.surjective o
  refine (hr v t).symm.trans (Iff.trans ?_ (hr v u))
  cases v with
  | inl i => exact hoo i
  | inr j => exact hmm j

/-- Once a role fixes the retained movable set, one support works for every
compatible realization of this stream, including different placements of all
unretained movable occurrences. -/
theorem chen_frozen_support {α O A I : Type*} [Fintype α] [Fintype O]
    [LinearOrder O] [Fintype A] [DecidableEq A]
    (M : Matroid α) (fallback : α) (old : O → α) (mov : A → α)
    (test : I → α) (keep : Finset A) (hground : ∀ o, Sum.elim old mov o ∈ M.E) :
    ∃ S : I → Finset (O ⊕ A), ∀ t : O ⊕ A → ℕ,
      Function.Injective t → StrictMono (fun o => t (.inl o)) →
      (∀ a, Sum.inr a ∈ keptOccurrences M (Sum.elim old mov) t ↔ a ∈ keep) →
      ∀ i, S i = occurrenceSupport M (Sum.elim old mov)
        (keptOccurrences M (Sum.elim old mov) t) (test i) := by
  classical
  let OK (t : O ⊕ A → ℕ) := Function.Injective t ∧ StrictMono (fun o => t (.inl o)) ∧
    ∀ a, Sum.inr a ∈ keptOccurrences M (Sum.elim old mov) t ↔ a ∈ keep
  by_cases h : ∃ t, OK t
  · obtain ⟨base, hb⟩ := h
    refine ⟨fun i => occurrenceSupport M (Sum.elim old mov)
      (keptOccurrences M (Sum.elim old mov) base) (test i), ?_⟩
    intro t hti hto ht i
    rw [chen_kept_eq_of_fixed_movable M fallback old mov base t hground hb.1 hti hb.2.1 hto
      (fun a => (hb.2.2 a).trans (ht a).symm)]
  · exact ⟨fun _ => ∅, fun t hi ho hm => (h ⟨t, hi, ho, hm⟩).elim⟩

/-- Affine functions from a frozen stream use exactly the specified shared
coordinates. The sign assertion is at the supplied vector itself, so a different
stream (with a different occurrence type) can use the same vector. -/
theorem chen_frozen_stream_affine {α O A I : Type*} [Fintype α] [Fintype O]
    [LinearOrder O] [Fintype A] [DecidableEq A] [DecidableEq I] {d : ℕ}
    (M : Matroid α) (fallback : α) (old : O → α) (mov : A → α)
    (test : I → α) (keep : Finset A) (hground : ∀ o, Sum.elim old mov o ∈ M.E)
    (coord : O ⊕ A → Option (Fin d)) (coef const : O ⊕ A → ℝ) :
    ∃ v : I → (Fin d → ℝ) →ₗ[ℝ] ℝ, ∃ c : I → ℝ, ∀ t : O ⊕ A → ℕ,
      Function.Injective t → StrictMono (fun o => t (.inl o)) →
      (∀ a, Sum.inr a ∈ keptOccurrences M (Sum.elim old mov) t ↔ a ∈ keep) →
      ∀ (R : Finset I) (x : Fin d → ℝ) (pivot : I → O ⊕ A),
        (∀ i, IsPivot M (Sum.elim old mov) t (test i) (pivot i)) →
        (∀ o, o ∈ keptOccurrences M (Sum.elim old mov) t →
          |pairedPivotScore (fun _ => coord) (fun _ => coef) (fun _ => const) x 0 o| = 2 ^ t o) →
        (∀ i, if i ∈ R then
          0 < pairedPivotScore (fun _ => coord) (fun _ => coef) (fun _ => const) x 0 (pivot i)
          else pairedPivotScore (fun _ => coord) (fun _ => coef) (fun _ => const) x 0 (pivot i) < 0) →
        ∀ i, if i ∈ R then 0 < v i x + c i else v i x + c i < 0 := by
  classical
  obtain ⟨S, hS⟩ := chen_frozen_support M fallback old mov test keep hground
  let Q : Fin 2 → I → Finset (O ⊕ A) := fun _ => S
  refine ⟨pairedPivotLinear Q (fun _ => coord) (fun _ => coef) 0,
    pairedPivotConstant Q (fun _ => coord) (fun _ => const) 0, ?_⟩
  intro t hti hto ht R x pivot hp htPow hm i
  let f := pairedPivotScore (fun _ => coord) (fun _ => coef) (fun _ => const) x 0
  have hpivot : pivot i ∈ S i ∧ ∀ o ∈ S i, t o ≤ t (pivot i) := by
    rw [hS t hti hto ht i]
    exact pivot_mem_support_and_max M (Sum.elim old mov) t hground hti (hp i)
  have habs (o : O ⊕ A) (ho : o ∈ S i) : |f o| = 2 ^ t o := by
    apply htPow
    rw [hS t hti hto ht i] at ho
    exact (mem_occurrenceSupport.mp ho).1
  have hdom : (∑ o ∈ (S i).erase (pivot i), |f o|) < |f (pivot i)| := by
    calc
      _ = ∑ o ∈ (S i).erase (pivot i), (2 : ℝ) ^ t o :=
        Finset.sum_congr rfl (fun o ho => habs o (Finset.mem_of_mem_erase ho))
      _ = ∑ k ∈ ((S i).erase (pivot i)).image t, (2 : ℝ) ^ k := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ he => hti he
      _ < (2 : ℝ) ^ t (pivot i) := by
        apply sum_two_pow_lt
        intro k hk
        obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hk
        apply lt_of_le_of_ne (hpivot.2 o (Finset.mem_of_mem_erase ho))
        exact fun he => Finset.ne_of_mem_erase ho (hti he)
      _ = _ := (habs _ hpivot.1).symm
  rw [← pairedPivot_score_sum_eq Q (fun _ => coord) (fun _ => coef) (fun _ => const) x 0 i]
  by_cases hi : i ∈ R
  · rw [if_pos hi]
    exact (sum_positive_iff_pivot_positive (S i) f hpivot.1 hdom).mpr
      (by simpa only [if_pos hi] using hm i)
  · rw [if_neg hi]
    exact (sum_negative_iff_pivot_negative (S i) f hpivot.1 hdom).mpr
      (by simpa only [if_neg hi] using hm i)

end TightCorner


