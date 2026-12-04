-- Prove2me | solution 1 for StatefulPricing.thm_3_4_proof_following
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:47:49.769587+00:00
-- url     : https://prove2.me/submissions/4f3c041d-274d-4696-afc0-66c3a30f610f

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

end SPAux

open StatefulPricing

theorem solution {T C W : ℕ} (c : Chase T C W) (hrank : Function.Injective c.rank)
    (hγ : IsFeasiblePolicy c.γ) (t : ℕ) (ht : c.tinit ≤ t) (hF : ¬ c.Missing t) :
    (c.coin t = false →
      c.I.demand c.rank t (c.priceAt t) = c.I.demand c.rank t (c.polPrice t) ∧
      ∀ i ∈ c.I.demand c.rank t (c.polPrice t), c.priceAt t i = c.polPrice t i) ∧
    (c.coin t = true → c.I.demand c.rank t (c.priceAt t) = ∅) := by
  classical
  obtain ⟨hDsub, hDmax, hDmin⟩ := SPAux.demand_spec c.rank c.I t (c.polPrice t)
  have hpol : ∀ i, 0 < c.polPrice t i ∧ c.polPrice t i ≤ 1 :=
    (hγ (c.I.active t) (c.polInv t)).1
  constructor
  · intro hcoin
    have hprice : c.priceAt t = c.hatPrice t (c.inv t) := by
      unfold Chase.priceAt Chase.price
      rw [hcoin]
      rfl
    have hgood : ∀ i, i ∈ c.I.active t → c.polInv t i ≤ c.inv t i →
        c.hatPrice t (c.inv t) i = c.polPrice t i := by
      intro i h1 h2
      dsimp only [Chase.hatPrice]
      rw [if_pos ⟨h1, h2⟩]
    have hge : ∀ i, c.polPrice t i ≤ c.hatPrice t (c.inv t) i := by
      intro i
      dsimp only [Chase.hatPrice]
      split_ifs
      · exact le_rfl
      · exact (hpol i).2
    have hDgood : ∀ i ∈ c.I.demand c.rank t (c.polPrice t),
        c.hatPrice t (c.inv t) i = c.polPrice t i := by
      intro i hi
      apply hgood i (hDsub hi)
      by_contra hlt
      push_neg at hlt
      apply hF
      refine ⟨i, ?_, hi⟩
      unfold Chase.bad
      exact Finset.mem_filter.mpr ⟨hDsub hi, hlt⟩
    have hule : ∀ B, c.I.utility t (c.hatPrice t (c.inv t)) B ≤ c.I.utility t (c.polPrice t) B := by
      intro B
      unfold Instance.utility
      have := Finset.sum_le_sum (s := B) (fun i _ => hge i)
      linarith
    have hueq : c.I.utility t (c.hatPrice t (c.inv t)) (c.I.demand c.rank t (c.polPrice t)) =
        c.I.utility t (c.polPrice t) (c.I.demand c.rank t (c.polPrice t)) := by
      unfold Instance.utility
      rw [Finset.sum_congr rfl hDgood]
    obtain ⟨hHsub, hHmax, hHmin⟩ := SPAux.demand_spec c.rank c.I t (c.hatPrice t (c.inv t))
    have h1 := hHmin _ hDsub (fun B hB => by
      have a := hule B
      have b := hDmax B hB
      linarith)
    have h2 := hDmin _ hHsub (fun B hB => by
      have a := hDmax B hB
      have b := hHmax _ hDsub
      have e := hule (c.I.demand c.rank t (c.hatPrice t (c.inv t)))
      linarith)
    have heq := hrank (le_antisymm h1 h2)
    rw [hprice]
    exact ⟨heq, hDgood⟩
  · intro hcoin
    have hprice : c.priceAt t = fun _ => (1 : ℝ) := by
      unfold Chase.priceAt Chase.price
      rw [hcoin]
      rfl
    rw [hprice]
    obtain ⟨hHsub, hHmax, -⟩ := SPAux.demand_spec c.rank c.I t (fun _ => (1 : ℝ))
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hia := hHsub hi
    unfold Instance.active at hia
    obtain ⟨hiR, hta, hte⟩ := Finset.mem_filter.mp hia
    have ht1 : 1 ≤ t := le_trans (c.I.one_le_ta i hiR) hta
    have htT : t ≤ T := le_trans hte (c.I.te_le_T i hiR)
    have hv := c.I.v_lt_one t ht1 htT _ hHsub
    have h0 := hHmax ∅ (Finset.empty_subset _)
    unfold Instance.utility at h0
    rw [c.I.v_empty, Finset.sum_empty, Finset.sum_const, nsmul_eq_mul, mul_one, sub_zero] at h0
    have hcard : (1 : ℝ) ≤ ((c.I.demand c.rank t (fun _ => (1 : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
    linarith
