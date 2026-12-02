-- Prove2me | solution 1 for SkipListConc.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:00:26.484575+00:00
-- url     : https://prove2.me/submissions/9029698a-298f-4713-82cb-1e96a9ff730d

import Mathlib
import Definitions.hex_41.hex_6d.Def_SkipListConc_servedHeight
import Definitions.hex_8e.hex_ba.Def_SkipListConc_levelInfo
import Definitions.hex_75.hex_9f.Def_SkipListConc_levelWplus
import Definitions.hex_2d.hex_b4.Def_SkipListConc_scanStart
import Definitions.hex_24.hex_ac.Def_SkipListConc_levelC
import Definitions.hex_fa.hex_f8.Def_SkipListConc_levelCplus

section
namespace SkipListConc.Dev.L410

/-- The height of `y` at time `t` as read from level information `F`. -/
noncomputable def rd {α : Type*} [LinearOrder α] (σ : List α)
    (F : (z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) (t : ℕ) (y : α) : ℕ :=
  if hy : y ∈ σ.toFinset then
    F ⟨y, hy⟩ ⟨(σ.take t).count y,
      Nat.lt_succ_of_le ((List.take_sublist _ _).count_le y)⟩
  else 0

lemma rd_levelInfo (p : ℝ) {K : ℕ} {α Ω : Type*} [LinearOrder α]
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (m : ℕ) (ω : Ω) (t : ℕ) (y : α)
    (hy : y ∈ σ.toFinset) :
    rd σ (SkipListConc.levelInfo p ξ σ m ω) t y = min (SkipListConc.heightAt p ξ σ t y ω) m := by
  simp [rd, hy, SkipListConc.levelInfo, SkipListConc.truncTraj, SkipListConc.heightAt,
    SkipListConc.opCount]

lemma present_sub {α : Type*} [LinearOrder α] (σ : List α) (t : ℕ) :
    SkipListConc.presentAt σ t ⊆ σ.toFinset := by
  intro y hy
  unfold SkipListConc.presentAt at hy
  exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hy))

lemma get_mem {α : Type*} [LinearOrder α] (σ : List α) (t : Fin σ.length) :
    σ.get t ∈ σ.toFinset := List.mem_toFinset.2 (List.get_mem _ _)

lemma levelSteps_congr {α : Type*} [LinearOrder α] (S : Finset α) (h h' : α → ℕ) (x : α) (ℓ : ℕ)
    (H : ∀ y ∈ S, (ℓ ≤ h y ↔ ℓ ≤ h' y) ∧ (h y ≤ ℓ ↔ h' y ≤ ℓ)) :
    SkipListConc.levelSteps S h x ℓ = SkipListConc.levelSteps S h' x ℓ := by
  unfold SkipListConc.levelSteps
  congr 1
  apply Finset.filter_congr
  intro y hy
  have h1 := (H y hy).1
  refine and_congr Iff.rfl (and_congr h1 ?_)
  apply forall_congr'; intro w
  apply forall_congr'; intro hw
  rw [(H w hw).2]

end SkipListConc.Dev.L410

namespace SkipListConc

open Dev.L410 in
theorem chk_lemma_4_10 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α Ω : Type*} [LinearOrder α]
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (L : ℕ) (hL : 1 ≤ L) (ℓ : ℕ)
    (hℓ1 : 1 ≤ ℓ) (hℓL : ℓ ≤ L) :
    ((∀ t : Fin σ.length,
        ∃ g : ((z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) → Prop,
          ∀ ω, (servedHeight p ξ σ t ω ≤ ℓ - 1 ↔ g (levelInfo p ξ σ ℓ ω))) ∧
      (∃ g : ((z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) → ℕ,
          ∀ ω, levelWplus p ξ σ ℓ ω = g (levelInfo p ξ σ ℓ ω)) ∧
      (∀ t : Fin σ.length,
        ∃ g : ((z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) → WithBot α,
          ∀ ω, servedHeight p ξ σ t ω ≤ ℓ - 1 →
            scanStart p ξ σ ℓ t ω = g (levelInfo p ξ σ ℓ ω))) ∧
    (∃ g : ((z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) → ℕ,
        ∀ ω, levelCplus p ξ σ ℓ ω = g (levelInfo p ξ σ (ℓ + 1) ω)) ∧
    (∃ g : ((z : σ.toFinset) → Fin (σ.count (z : α) + 1) → ℕ) → ℕ,
        ∀ ω, levelC p ξ σ ℓ ω = g (levelInfo p ξ σ (ℓ + 1) ω)) := by
  have hsv : ∀ (m : ℕ) (ω : Ω) (t : Fin σ.length),
      rd σ (levelInfo p ξ σ m ω) t (σ.get t) = min (servedHeight p ξ σ t ω) m := fun m ω t =>
    rd_levelInfo p ξ σ m ω t _ (get_mem σ t)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    refine ⟨fun F => rd σ F t (σ.get t) ≤ ℓ - 1, fun ω => ?_⟩
    beta_reduce; rw [hsv]; omega
  · refine ⟨fun F => (Finset.univ.filter fun t : Fin σ.length => rd σ F t (σ.get t) ≤ ℓ - 1).card,
      fun ω => ?_⟩
    unfold levelWplus
    congr 1
    apply Finset.filter_congr
    intro t _
    beta_reduce; rw [hsv]; omega
  · intro t
    refine ⟨fun F => ((presentAt σ t).filter fun y => y ≤ σ.get t ∧ ℓ ≤ rd σ F t y).max,
      fun ω _ => ?_⟩
    unfold scanStart
    congr 1
    apply Finset.filter_congr
    intro y hy
    rw [rd_levelInfo p ξ σ ℓ ω t y (present_sub σ t hy)]
    simp only [le_min_iff, le_refl, and_true]
  · refine ⟨fun F => ∑ t ∈ Finset.univ.filter (fun t : Fin σ.length => rd σ F t (σ.get t) ≤ ℓ - 1),
      levelSteps (presentAt σ t) (rd σ F t) (σ.get t) ℓ, fun ω => ?_⟩
    unfold levelCplus gapA
    have hf : (Finset.univ.filter fun t : Fin σ.length => servedHeight p ξ σ t ω ≤ ℓ - 1) =
        Finset.univ.filter (fun t : Fin σ.length =>
          rd σ (levelInfo p ξ σ (ℓ + 1) ω) t (σ.get t) ≤ ℓ - 1) := by
      apply Finset.filter_congr
      intro t _
      beta_reduce; rw [hsv]; omega
    rw [hf]
    apply Finset.sum_congr rfl
    intro t _
    apply levelSteps_congr
    intro y hy
    rw [rd_levelInfo p ξ σ (ℓ + 1) ω t y (present_sub σ t hy)]
    omega
  · refine ⟨fun F => ∑ t ∈ Finset.univ.filter (fun t : Fin σ.length => rd σ F t (σ.get t) ≤ ℓ),
      levelSteps (presentAt σ t) (rd σ F t) (σ.get t) ℓ, fun ω => ?_⟩
    unfold levelC gapA
    have hf : (Finset.univ.filter fun t : Fin σ.length => servedHeight p ξ σ t ω ≤ ℓ) =
        Finset.univ.filter (fun t : Fin σ.length =>
          rd σ (levelInfo p ξ σ (ℓ + 1) ω) t (σ.get t) ≤ ℓ) := by
      apply Finset.filter_congr
      intro t _
      beta_reduce; rw [hsv]; omega
    rw [hf]
    apply Finset.sum_congr rfl
    intro t _
    apply levelSteps_congr
    intro y hy
    rw [rd_levelInfo p ξ σ (ℓ + 1) ω t y (present_sub σ t hy)]
    omega

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_10 := @SkipListConc.chk_lemma_4_10
