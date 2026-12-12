-- Prove2me | Definitions.hex_3b.hex_42.Def_MTightCornerMixedMiss
-- name    : MTightCornerMixedMiss
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:24:22.531287+00:00
-- url     : https://prove2.me/theorems/3b425c44-5cc8-50c4-81ad-2dc97e887189
-- title:
--   Matroid prophet module Submission.TightCorner.MixedMiss
-- statement:
--   Module `Submission.TightCorner.MixedMiss` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/MixedMiss.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_be.hex_95.Def_MTightCornerDoubleRank
import Definitions.hex_6a.hex_c2.Def_MTightCornerMixedPath
import Definitions.hex_f9.hex_06.Def_MOAIProbabilityMatroidProphetGroupConditioning

namespace TightCorner.Zen
open OAI.MatroidProphet Finset
attribute [local instance] Classical.propDecidable
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (D : ℕ → Set α) (G : ℕ → Finset α)
variable (q : α → ℝ) (h : ℕ) (Y : Finset α)
variable (Zext : Set α)
variable (hG : Pairwise (fun i j => Disjoint (G i) (G j)))
variable (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1)

include hG in
theorem mask_before (C V : Finset α) (hV : V ⊆ G h) (j : ℕ) (hj : j < h) :
    mask G (C ∪ V) j = mask G C j := by
  ext e
  simp only [mask,Set.mem_inter_iff,mem_coe,mem_union]
  exact ⟨fun ⟨he,hj'⟩ => ⟨he.resolve_right (fun hv => disjoint_left.mp (hG hj.ne) hj' (hV hv)),hj'⟩,
    fun ⟨he,hj'⟩ => ⟨Or.inl he,hj'⟩⟩

theorem mask_at (C V : Finset α) (hC : C ⊆ univ \ G h) (hV : V ⊆ G h) :
    mask G (C ∪ V) h = (V : Set α) := by
  ext e
  simp only [mask,Set.mem_inter_iff,mem_coe,mem_union]
  exact ⟨fun ⟨he,hj⟩ => he.resolve_left (fun hc => (mem_sdiff.mp (hC hc)).2 hj),fun he => ⟨Or.inr he,hV he⟩⟩

include hG in
theorem nom_before (C V : Finset α) (hV : V ⊆ G h) :
    nominalPath M hE κ D (mask G (C ∪ V)) h = nominalPath M hE κ D (mask G C) h := by
  funext k
  exact nominalPath_congr_prefix M hE κ D _ D _ h (fun _ _ => rfl) (mask_before G h hG C V hV) k

include hG in
theorem lower_before (C V T W : Finset α) (hV : V ⊆ G h) (hW : W ⊆ G h) (b : ℤ) :
    lowerCompetition M hE κ D (mask G (C ∪ V)) (mask G (T ∪ W)) b h =
      lowerCompetition M hE κ D (mask G C) (mask G T) b h :=
  lowerCompetition_congr_prefix M hE κ D _ _ D _ _ h (fun _ _ => rfl)
    (mask_before G h hG C V hV) (mask_before G h hG T W hW) b

include hG in
private theorem refresh :
    bitsExpectation q univ (fun C => ((misses M hE κ D (mask G C) h Y (Zext ∪ mask G C h)).card : ℝ)) =
    bitsExpectation q (G h) (fun V => bitsExpectation q univ (fun C =>
      ((misses M hE κ D (mask G C) h Y (Zext ∪ (V : Set α))).card : ℝ))) := by
  rw [bitsExpectation_comm q q (G h) univ, bitsExpectation_split q univ (G h) (subset_univ _),
    bitsExpectation_split q univ (G h) (subset_univ _) (fun C => bitsExpectation q (G h) _)]
  apply bitsExpectation_congr
  intro C hC
  let f := fun V : Finset α => ((misses M hE κ D (mask G C) h Y (Zext ∪ (V : Set α))).card : ℝ)
  refine Eq.trans (b := bitsExpectation q (G h) f) ?_ ?_
  · apply bitsExpectation_congr
    intro V hV
    unfold f misses
    rw [mask_at G h C V hC hV, nom_before M hE κ D G h hG C V hV]
  · rw [← bitsExpectation_const q (G h) (bitsExpectation q (G h) f)]
    apply bitsExpectation_congr
    intro V hV
    unfold f misses
    rw [nom_before M hE κ D G h hG C V hV]

include hG hq0 hq1 in
private theorem hit_bound (e : α) (V : Set α) :
    bitsExpectation q univ (fun C => if e ∈ misses M hE κ D (mask G C) h Y V then (1:ℝ) else 0) ≤
    2 * bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
      ∑ i ∈ range (pathHorizon h-1), win M hE κ D G e h V i C T)) := by
  let m := pathHorizon h-1
  have hm : -(m:ℤ) = activation h + 1 := by unfold m pathHorizon activation; omega
  by_cases hb : e ∈ densityExpansion M hE κ (D h) (M.closure ∅)
  · have h0 (C : Finset α) : e ∉ misses M hE κ D (mask G C) h Y V := by
      intro he
      obtain ⟨_,_,b,hb',_,_,hn⟩ := mem_filter.mp he
      have hh := nominalPath_mono M hE κ D (mask G C) h (show activation h ≤ b-1 by omega)
      rw [nominalPath_baseline] at hh
      exact hn (M.mem_closure_of_mem (Or.inl (hh hb)) (by simp [hE]))
    simp only [h0,ite_false,bitsExpectation_const]
    apply mul_nonneg (by norm_num)
    exact bitsExpectation_nonneg q hq0 hq1 univ (fun C _ => bitsExpectation_nonneg q hq0 hq1 univ
      (fun T _ => sum_nonneg fun i _ => by unfold win; dsimp only; split <;> norm_num))
  have hp := path_mixed M hE κ D G q e h V hG hq0 hq1 m hm.ge
  have hz (C : Finset α) : e ∉ nominalPath M hE κ D (mask G C) h (-(m:ℤ)) := by
    rw [hm,nominalPath_baseline_gap,nominalPath_baseline]; exact hb
  simp only [hz,ite_false,bitsExpectation_const,add_zero] at hp
  refine le_trans ?_ hp
  apply bitsExpectation_mono q hq0 hq1
  intro C _
  have hn (i : ℕ) (_ : i ∈ range m) : 0 ≤ hole M e V
      (nominalPath M hE κ D (mask G C) h (-(i:ℤ))) (nominalPath M hE κ D (mask G C) h (-(i:ℤ)-1)) := by
    unfold hole; split_ifs <;> norm_num
  split
  next he =>
    obtain ⟨_,_,b,hl,hr,hx,hy⟩ := mem_filter.mp he
    refine le_trans ?_ (single_le_sum hn (show (-b).toNat ∈ range m from mem_range.mpr (by omega)))
    rw [show -((-b).toNat:ℤ) = b by omega,hole,if_pos hx,if_neg hy]
  next => exact sum_nonneg hn

include hG hq0 hq1 in
theorem miss_mixed (R : Finset α) (hR : ∀ e ∈ Y, e ∉ D h → e ∈ R) :
    bitsExpectation q univ (fun C => ((misses M hE κ D (mask G C) h Y (Zext ∪ mask G C h)).card : ℝ)) ≤
    2 * bitsExpectation q univ (fun C => bitsExpectation q univ (fun T =>
      ∑ i ∈ range (pathHorizon h-1), ∑ e ∈ R, bitsExpectation q (G h) (fun V =>
        win M hE κ D G e h (Zext ∪ (V : Set α)) i C T))) := by
  rw [refresh M hE κ D G q h Y Zext hG]
  let F := fun (V C T : Finset α) => ∑ i ∈ range (pathHorizon h-1), ∑ e ∈ R,
    win M hE κ D G e h (Zext ∪ (V : Set α)) i C T
  have hF (V : Finset α) : bitsExpectation q univ (fun C =>
      ((misses M hE κ D (mask G C) h Y (Zext ∪ (V : Set α))).card : ℝ)) ≤
      2 * bitsExpectation q univ (fun C => bitsExpectation q univ (F V C)) := by
    have hid (C : Finset α) : ((misses M hE κ D (mask G C) h Y (Zext ∪ (V : Set α))).card : ℝ) =
        ∑ e ∈ R, if e ∈ misses M hE κ D (mask G C) h Y (Zext ∪ (V : Set α)) then (1:ℝ) else 0 := by
      let W := misses M hE κ D (mask G C) h Y (Zext ∪ (V : Set α))
      have he : R.filter (fun e => e ∈ W) = W := by
        ext e; rw [mem_filter,and_iff_right_of_imp]
        exact fun he => hR _ (mem_filter.mp he).1 (mem_filter.mp he).2.1
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]
    simp only [hid,F,bitsExpectation_sum,mul_sum]
    rw [sum_comm (s := range _) (t := R)]
    apply sum_le_sum
    intro e _
    simpa only [bitsExpectation_sum,mul_sum] using hit_bound M hE κ D G q h Y hG hq0 hq1 e (Zext ∪ (V : Set α))
  refine (bitsExpectation_mono q hq0 hq1 (G h) (fun V _ => hF V)).trans_eq ?_
  rw [bitsExpectation_mul_left, bitsExpectation_comm q q (G h) univ]
  congr 1
  apply bitsExpectation_congr
  intro C _
  rw [bitsExpectation_comm q q (G h) univ]
  simp only [F,bitsExpectation_sum]

end
end TightCorner.Zen


