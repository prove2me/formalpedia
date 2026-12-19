-- Prove2me | solution 1 for MultidimBFM.cheap_half_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:32:51.765821+00:00
-- url     : https://prove2.me/submissions/ba855154-0d27-4b7a-bb2c-960f5f5f4041

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

open Finset MultidimBFM

namespace HalfAux

theorem prefix_hit_  {n : ℕ} (a : Fin n → ℝ) (r t base : ℝ) (T : Finset (Fin n))
    (hsmall : ∀ e ∈ T, 0 ≤ a e ∧ a e < r) (hlo : base < t) (hhi : t ≤ base + ∑ e ∈ T, a e) :
    ∃ T' ⊆ T, t ≤ base + ∑ e ∈ T', a e ∧ base + ∑ e ∈ T', a e < t + r := by
  classical
  induction T using Finset.induction_on with
  | empty => simp at hhi; linarith
  | insert e T heT ih =>
    rw [Finset.sum_insert heT] at hhi
    by_cases h : t ≤ base + ∑ x ∈ T, a x
    · obtain ⟨T', hT', h1, h2⟩ := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx)) h
      exact ⟨T', hT'.trans (Finset.subset_insert _ _), h1, h2⟩
    · push Not at h
      refine ⟨insert e T, subset_refl _, ?_, ?_⟩
      · rw [Finset.sum_insert heT]; linarith
      · rw [Finset.sum_insert heT]
        have := (hsmall e (Finset.mem_insert_self e T)).2
        linarith


variable {n k : ℕ} (owner : Fin n → Fin k)

theorem totalCost_mono' {c : Profile n k} (hc : ∀ i, IsCostFn owner i (c i)) {S T : Finset (Fin n)}
    (h : S ⊆ T) : totalCost owner c S ≤ totalCost owner c T :=
  Finset.sum_le_sum (fun i _ => (hc i).2.2 _ _ (Finset.inter_subset_inter_right h))

theorem tc_super (c : Profile n k) (hsup : ∀ i, IsSuperadditive (c i)) (S T : Finset (Fin n))
    (hST : Disjoint S T) :
    totalCost owner c S + totalCost owner c T ≤ totalCost owner c (S ∪ T) := by
  unfold totalCost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.union_inter_distrib_right]
  exact hsup i _ _ (Finset.disjoint_of_subset_left Finset.inter_subset_left
    (Finset.disjoint_of_subset_right Finset.inter_subset_left hST))

theorem tc_nonneg' (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i)) (S : Finset (Fin n)) :
    0 ≤ totalCost owner c S := by
  unfold totalCost
  refine Finset.sum_nonneg fun i _ => ?_
  have h := (hc i).2.2 ∅ (S ∩ G owner i) (Finset.empty_subset _)
  rw [(hc i).2.1] at h; exact h

theorem cheap_sweep_ (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i))
    (v : Finset (Fin n) → ℝ) (B δ w : ℝ) (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (A S Z : Finset (Fin n)) (hZA : Z ⊆ A) (hZc : totalCost owner c Z ≤ B / 2) (hvpos : 0 < v Z)
    (hZw : v Z ≤ w) (hwZ : w ≤ (1 + δ) * v Z)
    (hS : IsCDemandMax owner v c A (2 * δ * w / B) w S) :
    totalCost owner c S ≤ B ∧ (1 - δ * (1 + δ)) * v Z ≤ v S := by
  obtain ⟨hSA, hSv, hSmax⟩ := hS
  have h1 := hSmax Z hZA hZw
  have hκB : 2 * δ * w / B * B = 2 * δ * w := by field_simp
  have hvZ : 0 ≤ v Z := by nlinarith
  have hw0 : 0 ≤ w := le_trans hvZ hZw
  have hκ0 : 0 ≤ 2 * δ * w / B := by positivity
  have hZc' : 2 * δ * w / B * totalCost owner c Z ≤ δ * w := by
    have := mul_le_mul_of_nonneg_left hZc hκ0
    calc 2 * δ * w / B * totalCost owner c Z ≤ 2 * δ * w / B * (B / 2) := this
      _ = δ * w := by field_simp
  have hcS := tc_nonneg' owner c hc S
  have hobj : v Z - δ * w ≤ v S - 2 * δ * w / B * totalCost owner c S := by linarith
  have hkey : (1 - δ) * w ≤ v Z := by nlinarith
  refine ⟨?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hwp : 0 < w := lt_of_lt_of_le hvpos hZw
    have h := mul_lt_mul_of_pos_left hcon (show 0 < 2 * δ * w / B by positivity)
    rw [hκB] at h; nlinarith
  · have : 0 ≤ 2 * δ * w / B * totalCost owner c S := mul_nonneg hκ0 hcS
    nlinarith

theorem cheap_half_split_ (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i))
    (hsup : ∀ i, IsSuperadditive (c i))
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℝ) (hB : 0 ≤ B) (A : Finset (Fin n)) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Z ⊆ A, totalCost owner c Z ≤ B ∧ (1 / 2 - ρ) * vStar owner v B c A ≤ v Z ∧
      ((Z.card : ℝ) * ρ ≤ 1 ∨ totalCost owner c Z ≤ B / 2) := by
  classical
  have tc_empty : totalCost owner c ∅ = 0 := by
    unfold totalCost
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.empty_inter]; exact (hc i).2.1
  have hne : (A.powerset.filter (fun T => totalCost owner c T ≤ B)).Nonempty :=
    ⟨∅, by simp [tc_empty, hB]⟩
  have hmax : ∃ O ∈ A.powerset.filter (fun T => totalCost owner c T ≤ B),
      v O = fmax (A.powerset.filter (fun T => totalCost owner c T ≤ B)) v := by
    unfold fmax; rw [dif_pos hne]
    obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' hne v
    exact ⟨a, ha, h.symm⟩
  obtain ⟨O, hO, hOv⟩ := hmax
  rw [Finset.mem_filter, Finset.mem_powerset] at hO
  have hvs : vStar owner v B c A = v O := by unfold vStar; exact hOv.symm
  rw [hvs]
  set OPT := v O with hOPT
  have hmonoC : ∀ S T, S ⊆ T → totalCost owner c S ≤ totalCost owner c T := fun S T h =>
    totalCost_mono' owner hc h
  by_cases hpos : OPT ≤ 0
  · refine ⟨∅, Finset.empty_subset _, by rw [tc_empty]; exact hB, ?_, Or.inl (by simp)⟩
    have : OPT = 0 := le_antisymm hpos (hv.2 O)
    rw [this, hv.1]; simp
  push Not at hpos
  obtain ⟨I, hI⟩ := hxos
  obtain ⟨⟨a, haI, haO⟩, -⟩ := hI O
  have hle : ∀ Z, ∑ i ∈ Z, a i ≤ v Z := fun Z => (hI Z).2 ⟨a, haI, rfl⟩
  simp only at haO
  have hnn : ∀ e ∈ O, 0 ≤ a e := by
    intro e he
    have h1 := hle (O.erase e)
    have h2 := hmono _ _ (Finset.erase_subset e O)
    have h3 : ∑ i ∈ O, a i = a e + ∑ i ∈ O.erase e, a i := (Finset.add_sum_erase O a he).symm
    linarith
  set G := O.filter (fun e => ρ * OPT ≤ a e) with hG
  have hGO : G ⊆ O := Finset.filter_subset _ _
  have hsumG : ∑ e ∈ G, a e ≤ OPT := by
    rw [hOPT, ← haO]
    exact Finset.sum_le_sum_of_subset_of_nonneg hGO (fun e he _ => hnn e he)
  have hcardG : (G.card : ℝ) * ρ ≤ 1 := by
    have : (G.card : ℝ) * (ρ * OPT) ≤ ∑ e ∈ G, a e := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun e he => (Finset.mem_filter.mp he).2)
    have h2 : (G.card : ℝ) * ρ * OPT ≤ 1 * OPT := by nlinarith
    exact le_of_mul_le_mul_right h2 hpos
  by_cases hbig : (1 / 2 - ρ) * OPT ≤ ∑ e ∈ G, a e
  · exact ⟨G, hGO.trans hO.1, (hmonoC _ _ hGO).trans hO.2, hbig.trans (hle G), Or.inl hcardG⟩
  push Not at hbig
  -- grow `G` by small items of `O`
  have htot : ∑ e ∈ G, a e + ∑ e ∈ O \ G, a e = OPT := by
    rw [hOPT, ← haO, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hGO]
  obtain ⟨T', hT', h1, h2⟩ := prefix_hit_ a (ρ * OPT) ((1 / 2 - ρ) * OPT) (∑ e ∈ G, a e) (O \ G)
    (fun e he => by
      obtain ⟨heO, heG⟩ := Finset.mem_sdiff.mp he
      refine ⟨hnn e heO, ?_⟩
      by_contra hh; push Not at hh
      exact heG (Finset.mem_filter.mpr ⟨heO, hh⟩)) hbig (by nlinarith)
  set X := G ∪ T' with hX
  have hdisj : Disjoint G T' := Finset.disjoint_of_subset_right hT' Finset.disjoint_sdiff
  have hXO : X ⊆ O := Finset.union_subset hGO (hT'.trans Finset.sdiff_subset)
  have hXa : ∑ e ∈ X, a e = ∑ e ∈ G, a e + ∑ e ∈ T', a e := Finset.sum_union hdisj
  set Y := O \ X with hY
  have hYa : ∑ e ∈ Y, a e = OPT - ∑ e ∈ X, a e := by
    have := Finset.sum_union (Finset.disjoint_sdiff (s := X) (t := O)) (f := a)
    rw [Finset.union_sdiff_of_subset hXO] at this
    rw [hOPT, ← haO, this]; ring
  have hcXY : totalCost owner c X + totalCost owner c Y ≤ B := by
    have := tc_super owner c hsup X Y Finset.disjoint_sdiff
    rw [hY, Finset.union_sdiff_of_subset hXO] at this
    linarith [hO.2]
  have hcX := tc_nonneg' owner c hc X
  have hcY := tc_nonneg' owner c hc Y
  by_cases hXc : totalCost owner c X ≤ B / 2
  · refine ⟨X, hXO.trans hO.1, (hmonoC _ _ hXO).trans hO.2, ?_, Or.inr hXc⟩
    have := hle X; linarith
  · refine ⟨Y, Finset.sdiff_subset.trans hO.1, (hmonoC _ _ Finset.sdiff_subset).trans hO.2, ?_,
      Or.inr (by linarith)⟩
    have := hle Y
    nlinarith

end HalfAux

open MultidimBFM in
theorem solution {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i))
    (hsup : ∀ i, IsSuperadditive (c i))
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℝ) (hB : 0 ≤ B) (A : Finset (Fin n)) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Z ⊆ A, totalCost owner c Z ≤ B ∧ (1 / 2 - ρ) * vStar owner v B c A ≤ v Z ∧
      ((Z.card : ℝ) * ρ ≤ 1 ∨ totalCost owner c Z ≤ B / 2) :=
  HalfAux.cheap_half_split_ owner c hc hsup v hv hxos hmono B hB A ρ hρ
