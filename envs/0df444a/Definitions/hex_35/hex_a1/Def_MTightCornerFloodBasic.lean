-- Prove2me | Definitions.hex_35.hex_a1.Def_MTightCornerFloodBasic
-- name    : MTightCornerFloodBasic
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:36:43.393017+00:00
-- url     : https://prove2.me/theorems/35a19ea3-0dd5-589f-952e-ace0c12d6326
-- title:
--   Matroid prophet module Submission.TightCorner.FloodBasic
-- statement:
--   Module `Submission.TightCorner.FloodBasic` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/FloodBasic.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_93.hex_6f.Def_MOAIProbabilityMatroidProphetBaseline
import Mathlib
import Mathlib.Tactic.Linarith

/-! Charge the maximum excess in a set against a chronological scan of
its labels. No assumption on their rank is made. -/
namespace TightCorner.Flood
open OAI.MatroidProphet Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α : Type*} [Fintype α] [DecidableEq α] (M : Matroid α) (hE : M.E = Set.univ)

def pool (j : ℕ) (U : Finset α) := densityExpansion M hE j U (M.closure ∅)
def load (j : ℕ) (U : Finset α) : ℝ := (densityObjective M j U (pool M hE j U) : ℝ)

theorem pool_mono (j : ℕ) {D U : Set α} (hu : D ⊆ U) :
    densityExpansion M hE j D (M.closure ∅) ⊆ densityExpansion M hE j U (M.closure ∅) := by
  let X := densityExpansion M hE j D (M.closure ∅)
  let Y := densityExpansion M hE j U (M.closure ∅)
  let Z := M.closure (X ∪ Y)
  have hx : IsDensityMax M j D (M.closure ∅) X := (densityExpansion_spec M hE j D _).1
  have hy : IsDensityMax M j U (M.closure ∅) Y := (densityExpansion_spec M hE j U _).1
  have h1 := hx.2.2 (X ∩ Y) (flat_inter M hx.1 hy.1) (Set.subset_inter hx.2.1 hy.2.1)
  have h2 := densityObjective_supermod M hE j D X Y
  have hs : X ∪ Y ⊆ Z := M.subset_closure _ (by simp [hE])
  have h3 : densityObjective M j D Z - densityObjective M j D Y ≤
      densityObjective M j U Z - densityObjective M j U Y := by
    have hz : Y ⊆ Z := Set.subset_union_right.trans hs
    have hh : (D ∩ Z) \ (D ∩ Y) ⊆ (U ∩ Z) \ (U ∩ Y) := by
      rintro e ⟨⟨hd,hz'⟩,hn⟩
      exact ⟨⟨hu hd,hz'⟩,fun hy' => hn ⟨hd,hy'.2⟩⟩
    have hc := Set.ncard_mono hh
    have hd := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_inter_right D hz)
    have hv := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_inter_right U hz)
    unfold densityObjective; omega
  have hz : IsDensityMax M j U (M.closure ∅) Z := by
    refine ⟨M.isFlat_closure _,hy.2.1.trans (Set.subset_union_right.trans hs),?_⟩
    intro W hw hw'
    have := hy.2.2 W hw hw'
    unfold Z at h3 ⊢; omega
  exact (Set.subset_union_left.trans hs).trans ((densityExpansion_spec M hE j U _).2 Z hz)

theorem load_next (j : ℕ) (U : Finset α) : load M hE (j+1) U + natRank M (pool M hE (j+1) U) ≤
    load M hE j U := by
  have hx := (densityExpansion_spec M hE j U (M.closure ∅)).1.2.2 (pool M hE (j+1) U)
    (densityExpansion_flat ..) (densityExpansion_extensive ..)
  change densityObjective M j U _ ≤ densityObjective M j U (pool M hE j U) at hx
  have hi : densityObjective M (j+1) U (pool M hE (j+1) U) + natRank M (pool M hE (j+1) U) ≤
      densityObjective M j U (pool M hE j U) := by
    unfold densityObjective at hx ⊢; push_cast; linarith
  unfold load; exact_mod_cast hi

theorem load_zero (U : Finset α) : load M hE 0 U ≤ U.card := by
  have hc := Set.ncard_mono (show (U : Set α) ∩ pool M hE 0 U ⊆ U from Set.inter_subset_left)
  rw [Set.ncard_coe_finset] at hc
  simp only [load,densityObjective,Nat.cast_zero,zero_mul,sub_zero]
  exact_mod_cast hc

private theorem load_insert (j : ℕ) (U : Finset α) (e : α) :
    load M hE j (insert e U) ≤ load M hE j U + (if e ∈ pool M hE j U then 1 else 0) := by
  let X := pool M hE j U
  let Y := pool M hE j (insert e U)
  have hx : IsDensityMax M j U (M.closure ∅) X := (densityExpansion_spec M hE j U _).1
  have hy : IsDensityMax M j (insert e U : Finset α) (M.closure ∅) Y := (densityExpansion_spec M hE j _ _).1
  have h1 := hx.2.2 Y hy.1 hy.2.1
  have h2 : densityObjective M j (insert e U : Finset α) Y ≤ densityObjective M j U Y + 1 := by
    have hs : (↑(insert e U : Finset α) : Set α) ∩ Y ⊆ insert e ((U : Set α) ∩ Y) := by
      simp only [coe_insert]; grind
    have hc := (Set.ncard_mono hs).trans (Set.ncard_insert_le _ _)
    unfold densityObjective; omega
  have he : densityObjective M j (insert e U : Finset α) Y ≤ densityObjective M j U X +
      (if e ∈ X then 1 else 0) := by
    split_ifs with hm
    · omega
    by_cases hy' : e ∈ Y
    · have hlt : densityObjective M j U Y < densityObjective M j U X := by
        refine lt_of_le_of_ne h1 ?_
        intro eq
        have ht : IsDensityMax M j U (M.closure ∅) Y := ⟨hy.1,hy.2.1,fun A ha hb =>
          (hx.2.2 A ha hb).trans_eq eq.symm⟩
        exact hm ((densityExpansion_spec M hE j U _).2 Y ht hy')
      omega
    · have hsub : (↑(insert e U : Finset α) : Set α) ∩ Y = (U : Set α) ∩ Y := by
        ext a; simp only [coe_insert,Set.mem_inter_iff,Set.mem_insert_iff]; grind
      unfold densityObjective at h1 ⊢; rw [hsub]; omega
  unfold load
  unfold X Y at he
  split_ifs at he ⊢ <;> exact_mod_cast he

def earlier (time : α → ℕ) (U : Finset α) (e : α) := U.filter (fun f => time f < time e)

theorem scan (time : α → ℕ) (ht : Function.Injective time) (j : ℕ) (U : Finset α) :
    load M hE j U ≤ ∑ e ∈ U, if e ∈ pool M hE j (earlier time U e) then (1 : ℝ) else 0 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simp only [sum_empty,load,densityObjective,coe_empty,Set.empty_inter,Set.ncard_empty]
      push_cast; simp
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    obtain ⟨e,he,hm⟩ := Finset.exists_max_image U time hU
    have hlt : earlier time U e = U.erase e := by
      ext a; simp only [earlier,mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun h' => h.2.ne (congrArg time h'),h.1⟩,
        fun h => ⟨h.2,lt_of_le_of_ne (hm a h.2) (fun h' => h.1 (ht h'))⟩⟩
    have hprev (a : α) (ha : a ∈ U.erase e) : earlier time (U.erase e) a = earlier time U a := by
      have hx := hm a (mem_erase.mp ha).2
      ext x; simp only [earlier,mem_filter,mem_erase]; grind
    have hi := load_insert M hE j (U.erase e) e
    rw [insert_erase he] at hi
    rw [← Finset.sum_erase_add _ _ he,hlt]
    refine hi.trans (add_le_add_left ((ih _ (erase_ssubset he)).trans_eq ?_) _)
    exact sum_congr rfl (fun a ha => by rw [hprev a ha])

end
end TightCorner.Flood


