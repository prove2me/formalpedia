-- Prove2me | Definitions.hex_27.hex_db.Def_MTightCornerZenGroup
-- name    : MTightCornerZenGroup
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:30:58.69985+00:00
-- url     : https://prove2.me/theorems/27dba336-4dee-5f93-97c0-72fbe5607cda
-- title:
--   Matroid prophet module Submission.TightCorner.ZenGroup
-- statement:
--   Module `Submission.TightCorner.ZenGroup` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ZenGroup.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_e2.hex_90.Def_MTightCornerProxyListed

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm Finset TightCorner.Zen
noncomputable section
variable {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ) (d : MainMasks n)
  (w : Fin n → Option ℤ) (i : ℤ)
set_option maxHeartbeats 2000000

private theorem parity_cost (α β cost x y : ℝ) (h0 : α ≤ x + cost) (h1 : β ≤ y + cost) :
    (α + β) / 2 ≤ (x + y) / 2 + cost := by linear_combination h0 / 2 + h1 / 2

private theorem proxy_cost (z u r p m v g x : ℝ)
    (hz : z ≤ u + 8/9 * (K : ℝ) * v)
    (hu : (tau : ℝ) / 4 * u ≤ r) (hr : r ≤ p + m)
    (hm : m ≤ x / kappa / 20) (hv : v ≤ g + 4 * x / kappa) :
    (tau : ℝ) / 4 * z ≤ p + ((boost : ℝ)/4 * g + ((boost : ℝ)+1/20)*x/kappa) := by
  norm_num [tau,K,nu,kappa,boost] at *
  linarith

/-- Freeze higher guard bits R and average over the incoming guard stream C.
The proxy may depend on R, but never on the realized prefix C. -/
theorem group_transfer (Y : Finset (Fin n)) (hY : Y ⊆ trueGroup M d w i) :
    let ET := bitsExpectation (fun _ : Fin n => (tau : ℝ)) univ
    let high := higherTrueGroups M d w i
    (tau : ℝ) / 4 * ET (fun C => proxyMiss M hE ⟨d.H,d.D,C \ d.D,∅,false⟩ w i Y) ≤
    ET (fun C => ET (fun T => fairParityExpectation (fun a =>
      (trueLambda M hE ⟨d.H,d.D,C \ d.D,T \ d.D,a⟩ w i : ℝ)))) +
    ET (fun C => (boost : ℝ)/4 * (((C \ d.D) ∩ high).card : ℝ) +
      ((boost : ℝ)+1/20)*((d.D ∩ high).card : ℝ) / kappa) := by
  classical
  intro ET high
  let q := fun _ : Fin n => (tau : ℝ)
  have hp0 : 0 ≤ (tau : ℝ) := by norm_num [tau]
  have hp1 : (tau : ℝ) ≤ 1 := by norm_num [tau]
  let G := liveGroups M d w
  let D := groupMask M d w d.D
  let Z := fun C => proxyMiss M hE ⟨d.H,d.D,C \ d.D,∅,false⟩ w i Y
  let P := fun C => ET (fun T => fairParityExpectation (fun a =>
      (trueLambda M hE ⟨d.H,d.D,C \ d.D,T \ d.D,a⟩ w i : ℝ)))
  let cost := fun C : Finset (Fin n) => (boost : ℝ)/4 * (((C \ d.D) ∩ high).card : ℝ) +
      ((boost : ℝ)+1/20)*((d.D ∩ high).card : ℝ) / kappa
  have hG : Pairwise (fun r s => Disjoint (G r) (G s)) := fun r s hrs =>
    (pathGroups_disjoint M d w hrs).mono sdiff_subset sdiff_subset
  have each (R : Finset (Fin n)) : (tau : ℝ)/4 * ET Z ≤ ET (fun C => P (blend high C R)) + cost R := by
    by_cases hi : i ∈ groups M d w
    · let j := (groups M d w).idxOf i
      have hj : (groups M d w)[j]? = some i := groups_get?_idxOf M d w i hi
      have hy (e : Fin n) (he : e ∈ Y) (hn : e ∉ D j) : e ∈ G j := by
        have he' : e ∈ pathGroups M d w j := by
          change e ∈ (pathGroups M d w j : Set (Fin n))
          rw [pathGroups_coe,groupMask_at_key M d w univ j i hj,univ_inter]
          exact hY he
        refine mem_sdiff.mpr ⟨he',fun hd => hn ?_⟩
        unfold D
        rw [groupMask_at_key M d w d.D j i hj]; exact mem_inter.mpr ⟨hd,hY he⟩
      obtain ⟨V,f,hv,hf,hl⟩ := listed_proxy M hE d w i hj R
      let U := fun C => ((misses M hE kappa D (mask G C) j Y ((V : Set (Fin n)) ∪ mask G C j)).card : ℝ)
      have hz : ET Z ≤ ET U + 8/9 * (K : ℝ) * V.card := by
        unfold ET
        rw [← bitsExpectation_const q univ (8/9 * (K : ℝ) * V.card),← bitsExpectation_add]
        apply bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1)
        intro C _
        refine (proxyMiss_le M hE ⟨d.H,d.D,C \ d.D,∅,false⟩ w i Y V).trans_eq ?_
        unfold U
        rw [listedMiss,if_pos (show i ∈ groups M ⟨d.H,d.D,C \ d.D,∅,false⟩ w from hi),
          show mask G C = _ from live_mask M d w C]
        rfl
      refine proxy_cost _ _ _ _ _ _ _ _ hz
        (mixed_transfer M hE kappa D G j (tau : ℝ) V hG hp0 hp1 Y hy) ?_ hf hv
      unfold ET
      rw [← bitsExpectation_add]
      apply bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1)
      intro C _
      refine le_trans (bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1) univ (fun T _ =>
        parity_cost _ _ _ _ _ (hl C T false) (hl C T true))) ?_
      rw [bitsExpectation_add,bitsExpectation_const]; exact le_rfl
    · have hz : ET Z ≤ 0 := by
        refine le_trans (bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1) univ
          (g := fun _ => 0) ?_) (bitsExpectation_const _ _ _).le
        intro C _
        refine (proxyMiss_le M hE ⟨d.H,d.D,C \ d.D,∅,false⟩ w i Y ∅).trans_eq ?_
        simp only [listedMiss,if_neg (show i ∉ groups M ⟨d.H,d.D,C \ d.D,∅,false⟩ w from hi),
          card_empty,Nat.cast_zero,mul_zero,add_zero]
      refine (mul_nonpos_of_nonneg_of_nonpos (by linarith) hz).trans (add_nonneg ?_ ?_)
      · exact bitsExpectation_nonneg q (fun _ => hp0) (fun _ => hp1) univ (fun _ _ =>
          bitsExpectation_nonneg q (fun _ => hp0) (fun _ => hp1) univ (fun _ _ =>
            div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)))
      · unfold cost; have hb : 0 ≤ (boost : ℝ) := by norm_num [boost]
        positivity
  have h := bitsExpectation_mono q (fun _ => hp0) (fun _ => hp1) univ (fun R _ => each R)
  unfold ET at h
  rw [bitsExpectation_const,bitsExpectation_add,bitsExpectation_comm,
    blend_mean q univ high (subset_univ _) P] at h
  exact h

end
end TightCorner.ChenPolicy


