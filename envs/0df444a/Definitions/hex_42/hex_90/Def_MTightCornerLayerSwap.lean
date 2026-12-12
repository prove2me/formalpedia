-- Prove2me | Definitions.hex_42.hex_90.Def_MTightCornerLayerSwap
-- name    : MTightCornerLayerSwap
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:24:38.571321+00:00
-- url     : https://prove2.me/theorems/429037da-2350-5fbb-9e86-82c87db9e077
-- title:
--   Matroid prophet module Submission.TightCorner.LayerSwap
-- statement:
--   Module `Submission.TightCorner.LayerSwap` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/LayerSwap.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_21.hex_8c.Def_MOAIProbabilityMatroidProphetProductSplit
import Definitions.hex_c7.hex_8b.Def_MOAIProbabilityMatroidProphetResidualWitnesses

namespace TightCorner.Zen
open OAI.MatroidProphet Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α : Type*} [Fintype α] [DecidableEq α]

def blend (B C T : Finset α) := (C \ B) ∪ (T ∩ B)

theorem blend_mean (q : α → ℝ) (G B : Finset α) (hB : B ⊆ G) (f : Finset α → ℝ) :
    bitsExpectation q G (fun C => bitsExpectation q G (fun T => f (blend B C T))) =
    bitsExpectation q G f := by
  rw [bitsExpectation_split q G B hB, bitsExpectation_split q G B hB f]
  apply bitsExpectation_congr
  intro C hC
  have hh (V : Finset α) (hV : V ⊆ B) :
      bitsExpectation q G (fun T => f (blend B (C ∪ V) T)) = bitsExpectation q B (fun T => f (C ∪ T)) := by
    rw [bitsExpectation_restrict q G B hB _ (by
      intro T T' ht
      have he : T ∩ B = T' ∩ B := by
        ext i; by_cases hi : i ∈ B <;> simp [hi,ht]
      simp only [blend,he])]
    apply bitsExpectation_congr
    intro T hT
    have he : (C ∪ V) \ B = C := by
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun ⟨h,hb⟩ => h.resolve_right (fun hv => hb (hV hv)),fun hc => ⟨Or.inl hc,(mem_sdiff.mp (hC hc)).2⟩⟩
    simp only [blend, he, inter_eq_left.mpr hT]
  exact (bitsExpectation_congr q B hh).trans (bitsExpectation_const _ _ _)

private theorem select_mean (q : α → ℝ) (G B : Finset α) (hB : B ⊆ G) (e : α) (he : e ∈ G)
    (f : Finset α → ℝ) :
    bitsExpectation q G (fun C => bitsExpectation q G (fun T =>
      if e ∈ T then f (blend (B.erase e) C T) else 0)) = q e * bitsExpectation q G f := by
  rw [← blend_mean q G (B.erase e) ((erase_subset _ _).trans hB) f, ← bitsExpectation_mul_left]
  apply bitsExpectation_congr
  intro C _
  have heq (T : Finset α) : blend (B.erase e) C (insert e T) = blend (B.erase e) C T := by
    ext i; by_cases hi : i=e <;> simp [blend,hi]
  have h0 : bitsExpectation q (G.erase e) (fun T => if e ∈ T then f (blend (B.erase e) C T) else 0) = 0 := by
    refine Eq.trans ?_ (bitsExpectation_const q (G.erase e) 0)
    apply bitsExpectation_congr
    intro T hT
    exact if_neg (fun hh => notMem_erase e G (hT hh))
  rw [← insert_erase he, bitsExpectation_insert q (G.erase e) e (notMem_erase e G),
    bitsExpectation_insert q (G.erase e) e (notMem_erase e G)]
  simp only [h0, mem_insert_self, ite_true, heq]
  ring

/-- Guard mask V on the complement of a birth layer and test mask T on
that layer supply a fresh copy of V. Keep the focal guard bit unswapped.
This certifies a separate coloop for each paid label. -/
theorem layer_swap (M : Matroid α) (hE : M.E = Set.univ) (q : α → ℝ)
    (hq0 : ∀ e, 0 ≤ q e) (hq1 : ∀ e, q e ≤ 1) (G Y B : Finset α)
    (hB : B ⊆ G) (hY : Y ⊆ G) (P : Set α)
    (A S : Finset α → Finset α → Set α)
    (ha : ∀ C ⊆ G, ∀ T ⊆ G, A C T ⊆ M.closure (P ∪ ((C \ B : Finset α) : Set α)))
    (hs : ∀ C ⊆ G, ∀ T ⊆ G, S C T = ((B \ C ∩ T : Finset α) : Set α)) :
    (∑ e ∈ Y, q e * bitsExpectation q G (fun V =>
      if e ∈ B ∧ e ∉ M.closure (P ∪ (V : Set α)) then (1:ℝ) else 0)) ≤
    bitsExpectation q G (fun C => bitsExpectation q G (fun T => (conditionalRank M (S C T) (A C T) : ℝ))) := by
  let f := fun (e : α) (V : Finset α) => if e ∈ B ∧ e ∉ M.closure (P ∪ (V : Set α)) then (1:ℝ) else 0
  let g := fun (e : α) (C T : Finset α) => if e ∈ T then f e (blend (B.erase e) C T) else 0
  have he : ∀ e ∈ Y, q e * bitsExpectation q G (f e) = bitsExpectation q G
      (fun C => bitsExpectation q G (g e C)) := fun e he => (select_mean q G B hB e (hY he) (f e)).symm
  refine (sum_congr rfl he).le.trans ?_
  rw [← bitsExpectation_sum]
  apply bitsExpectation_mono q hq0 hq1
  intro C hC
  rw [← bitsExpectation_sum]
  apply bitsExpectation_mono q hq0 hq1
  intro T hT
  obtain ⟨Z,hZ,hcard,hspan⟩ := exists_rankWitness M hE (A C T) (S C T)
  have hi : (∑ e ∈ Y, g e C T) ≤ ∑ e ∈ Y, if e ∈ Z then (1:ℝ) else 0 := by
    apply sum_le_sum
    intro e _
    unfold g f
    split_ifs with ht hx hz <;> try norm_num
    have hc : e ∉ C := by
      intro h
      exact hx.2 (M.mem_closure_of_mem (Or.inr (show e ∈ blend (B.erase e) C T by simp [blend,h])) (by simp [hE]))
    have hmem : e ∈ S C T := by rw [hs _ hC _ hT]; simp [hx.1,hc,ht]
    let U := P ∪ (blend (B.erase e) C T : Set α)
    have hsub : A C T ∪ Z ⊆ M.closure U := by
      apply Set.union_subset
      · apply (ha _ hC _ hT).trans
        apply M.closure_mono
        refine Set.union_subset_union Set.Subset.rfl ?_
        intro x hx
        exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,
          fun h => (mem_sdiff.mp hx).2 (mem_erase.mp h).2⟩)
      · intro x hx
        have hne : x ≠ e := fun h => hz (h ▸ hx)
        have hm := hZ hx
        rw [hs _ hC _ hT] at hm
        have ht' := mem_inter.mp hm
        exact M.mem_closure_of_mem (Or.inr (mem_union_right _ (mem_inter.mpr
          ⟨ht'.2,mem_erase.mpr ⟨hne,(mem_sdiff.mp ht'.1).1⟩⟩))) (by simp [hE])
    exact (hx.2 (M.closure_subset_closure_of_subset_closure hsub (hspan hmem))).elim
  refine hi.trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← hcard]
  exact_mod_cast (show (Y.filter (fun e => e ∈ Z)).card ≤ Z.ncard by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_mono (fun _ hx => (mem_filter.mp hx).2))

end
end TightCorner.Zen


