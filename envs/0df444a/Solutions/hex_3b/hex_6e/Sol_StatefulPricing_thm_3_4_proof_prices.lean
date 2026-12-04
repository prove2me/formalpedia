-- Prove2me | solution 1 for StatefulPricing.thm_3_4_proof_prices
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:58:39.503228+00:00
-- url     : https://prove2.me/submissions/ff2082a9-414d-46c7-a74d-7f1c0338cb18

import Mathlib
import Definitions.hex_12.hex_7b.Def_StatefulPricing_Instance
import Definitions.hex_b5.hex_1f.Def_StatefulPricing_Chase

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace SPAux
open StatefulPricing

lemma demand_spec {T C W : ℕ} (rank : Finset ℕ → ℕ) (I : Instance T C W) (t : ℕ) (p : ℕ → ℝ) :
    I.demand rank t p ⊆ I.active t ∧
    (∀ B, B ⊆ I.active t → I.utility t p B ≤ I.utility t p (I.demand rank t p)) ∧
    (∀ A, A ⊆ I.active t → (∀ B, B ⊆ I.active t → I.utility t p B ≤ I.utility t p A) →
      rank (I.demand rank t p) ≤ rank A) := by
  classical
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image (I.active t).powerset (I.utility t p)
    ⟨∅, by simp⟩
  unfold Instance.demand
  dsimp only
  split_ifs with h
  · obtain ⟨hs1, hs2⟩ := Classical.choose_spec (Finset.exists_min_image _ rank h)
    rw [Finset.mem_filter, Finset.mem_powerset] at hs1
    exact ⟨hs1.1, fun B hB => hs1.2 B (Finset.mem_powerset.mpr hB), fun A hA hAm =>
      hs2 A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA,
        fun B hB => hAm B (Finset.mem_powerset.mp hB)⟩)⟩
  · exact absurd ⟨M, Finset.mem_filter.mpr ⟨hM, hMmax⟩⟩ h

lemma step_new {T C W : ℕ} (I : Instance T C W) (t : ℕ) (x : ℕ → ℕ) (S : Finset ℕ) (i : ℕ)
    (h1 : i ∈ I.active (t + 1)) (h0 : i ∉ I.active t) :
    I.step t x S i = I.cap i := by
  unfold Instance.step
  simp [h1, h0]

end SPAux

open StatefulPricing

theorem solution {T C W : ℕ} (c : Chase T C W) (hγ : IsFeasiblePolicy c.γ) :
    ∀ t, c.tinit ≤ t →
      Feasible (c.I.active t) (c.inv t) (c.hatPriceAt t) ∧
      Disjoint (c.I.demand c.rank t (c.priceAt t)) (c.bad t) ∧
      (∀ i ∈ c.I.active t, c.polPrice t i ≤ c.hatPriceAt t i) ∧
      (∀ i ∈ c.I.R, c.I.ta i = t → c.tinit < t → i ∈ c.good t) := by
  classical
  intro t ht
  have hpol : ∀ i, 0 < c.polPrice t i ∧ c.polPrice t i ≤ 1 :=
    (hγ (c.I.active t) (c.polInv t)).1
  have hpol0 : ∀ i ∈ c.I.active t, c.polInv t i = 0 → c.polPrice t i = 1 :=
    (hγ (c.I.active t) (c.polInv t)).2
  have hhat : ∀ i, 0 < c.hatPrice t (c.inv t) i ∧ c.hatPrice t (c.inv t) i ≤ 1 := by
    intro i
    dsimp only [Chase.hatPrice]
    split_ifs
    · exact hpol i
    · exact ⟨one_pos, le_rfl⟩
  have hbad1 : ∀ i ∈ c.bad t, c.hatPrice t (c.inv t) i = 1 := by
    intro i hi
    unfold Chase.bad at hi
    obtain ⟨-, hlt⟩ := Finset.mem_filter.mp hi
    dsimp only [Chase.hatPrice]
    rw [if_neg (fun h => by omega)]
  have hprice : ∀ i, (0 < c.priceAt t i ∧ c.priceAt t i ≤ 1) ∧ (i ∈ c.bad t → c.priceAt t i = 1) := by
    intro i
    unfold Chase.priceAt Chase.price
    cases c.coin t
    · exact ⟨hhat i, hbad1 i⟩
    · exact ⟨⟨one_pos, le_rfl⟩, fun _ => rfl⟩
  have hactive : ∀ s i, i ∈ c.I.active s ↔ i ∈ c.I.R ∧ c.I.ta i ≤ s ∧ s ≤ c.I.te i := by
    intro s i
    unfold Instance.active
    exact Finset.mem_filter
  refine ⟨⟨hhat, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi h0
    show c.hatPrice t (c.inv t) i = 1
    dsimp only [Chase.hatPrice]
    split_ifs with h
    · exact hpol0 i hi (by omega)
    · rfl
  · rw [Finset.disjoint_left]
    intro i hiH hib
    obtain ⟨hHsub, hHmax, -⟩ := SPAux.demand_spec c.rank c.I t (c.priceAt t)
    obtain ⟨hiR, hta, hte⟩ := (hactive t i).mp (hHsub hiH)
    have ht1 : 1 ≤ t := le_trans (c.I.one_le_ta i hiR) hta
    have htT : t ≤ T := le_trans hte (c.I.te_le_T i hiR)
    have hv := c.I.v_lt_one t ht1 htT _ hHsub
    have h0 := hHmax ∅ (Finset.empty_subset _)
    unfold Instance.utility at h0
    rw [c.I.v_empty, Finset.sum_empty, sub_zero] at h0
    have hsum : c.priceAt t i ≤ ∑ j ∈ c.I.demand c.rank t (c.priceAt t), c.priceAt t j :=
      Finset.single_le_sum (f := fun j => c.priceAt t j) (fun j _ => (hprice j).1.1.le) hiH
    rw [(hprice i).2 hib] at hsum
    linarith
  · intro i _
    show c.polPrice t i ≤ c.hatPrice t (c.inv t) i
    dsimp only [Chase.hatPrice]
    split_ifs
    · exact le_rfl
    · exact (hpol i).2
  · intro i hiR hta hlt
    have hi1 : i ∈ c.I.active t := (hactive t i).mpr ⟨hiR, hta.le, hta ▸ c.I.ta_le_te i hiR⟩
    unfold Chase.good
    refine Finset.mem_filter.mpr ⟨hi1, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, t = c.tinit + k + 1 := ⟨t - c.tinit - 1, by omega⟩
    have hi0 : i ∉ c.I.active (c.tinit + k) := by
      intro h
      have := ((hactive _ i).mp h).2.1
      omega
    subst hk
    have hinv : c.inv (c.tinit + k + 1) i = c.I.cap i := by
      unfold Chase.inv
      rw [show c.tinit + k + 1 - c.tinit = k + 1 by omega]
      exact SPAux.step_new _ _ _ _ _ hi1 hi0
    have hcap : c.polInv (c.tinit + k + 1) i = c.I.cap i := by
      cases hs : c.tinit + k with
      | zero =>
        rw [hs] at hi1
        show c.I.initInv i = _
        unfold Instance.initInv
        rw [if_pos hi1]
      | succ s =>
        rw [hs] at hi1 hi0
        exact SPAux.step_new _ _ _ _ _ hi1 hi0
    rw [hinv, hcap]
