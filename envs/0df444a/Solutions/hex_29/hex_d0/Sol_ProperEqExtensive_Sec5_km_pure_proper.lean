-- Prove2me | solution 1 for ProperEqExtensive.Sec5.km_pure_proper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:23:08.740573+00:00
-- url     : https://prove2.me/submissions/bbd43fd9-44e7-42a3-9430-6c85702dc2f0

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_3f.hex_90.Thm_ProperEqExtensive_Sec5_km_local_max_proper

namespace ProperEqExtensive.KPP

open ProperEqExtensive Classical Filter Topology

lemma geo_lim {m : ℕ} (hm : 0 < m) (εt : ℕ → ℝ) (hε : Tendsto εt atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun t => εt t ^ n / ∑ k : Fin m, εt t ^ (k : ℕ)) atTop
      (𝓝 (if n = 0 then 1 else 0)) := by
  have h1 : Tendsto (fun t => εt t ^ n) atTop (𝓝 ((0 : ℝ) ^ n)) := hε.pow n
  have h2 : Tendsto (fun t => ∑ k : Fin m, εt t ^ (k : ℕ)) atTop
      (𝓝 (∑ k : Fin m, (0 : ℝ) ^ (k : ℕ))) :=
    tendsto_finset_sum _ (fun k _ => hε.pow _)
  have hs : ∑ k : Fin m, (0 : ℝ) ^ (k : ℕ) = 1 := by
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  rw [hs] at h2
  have := h1.div h2 one_ne_zero
  rw [div_one] at this
  have e : (if n = 0 then (1 : ℝ) else 0) = 0 ^ n := by split_ifs with h <;> simp [h]
  rw [e]; exact this

theorem main {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    (∀ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (εt : ℕ → ℝ),
      (∀ t, 0 < εt t ∧ εt t < 1) → Filter.Tendsto εt Filter.atTop (nhds 0) →
      (∀ t i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s) →
      G.IsProperEq (fun j => pureMixed ((r j).symm ⟨0, Fintype.card_pos⟩))) ∧
    ∃ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (εt : ℕ → ℝ),
      (∀ t, 0 < εt t ∧ εt t < 1) ∧ Filter.Tendsto εt Filter.atTop (nhds 0) ∧
      ∀ t i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s := by
  have hlocal := fun ε h0 h1 => (ProperEqExtensive.Sec5.km_local_max_proper G Φ hpot ε h0 h1).1
  refine ⟨fun r εt hε hlim hloc => ?_, ?_⟩
  · refine ⟨fun t j (a : S j) => εt t ^ (r j a : ℕ) / ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ),
      εt, fun t => (hε t).1, hlim, ?_, fun t => hlocal (εt t) (hε t).1 (hε t).2 r (hloc t)⟩
    rw [tendsto_pi_nhds]; intro j
    rw [tendsto_pi_nhds]; intro a
    have := geo_lim (Fintype.card_pos (α := S j)) εt hlim (r j a : ℕ)
    convert this using 2
    simp only [pureMixed]
    have : (a = (r j).symm ⟨0, Fintype.card_pos⟩) ↔ ((r j a : ℕ) = 0) := by
      constructor
      · rintro rfl; simp
      · intro h; rw [Equiv.eq_symm_apply]; exact Fin.ext h
    by_cases h : (r j a : ℕ) = 0
    · rw [if_pos (this.2 h), if_pos h]
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]
  · set εt : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 2) with hεt
    have hε : ∀ t, 0 < εt t ∧ εt t < 1 := by
      intro t; simp only [hεt]
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]; have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith
    have hlim : Tendsto εt atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr (fun t => ?_)
      simp only [Function.comp, hεt]; push_cast; ring
    have hmax : ∀ t, ∃ r : ∀ i, S i ≃ Fin (Fintype.card (S i)),
        ∀ i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s :=
      fun t => (ProperEqExtensive.Sec5.km_local_max_proper G Φ hpot (εt t) (hε t).1 (hε t).2).2
    choose R hR using hmax
    obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber R
    have hinf : (Set.ofPred (fun t => R t = r)).Infinite := by
      have := Set.infinite_coe_iff.1 hr
      exact this
    set φ := Nat.nth (fun t => R t = r) with hφ
    have hφm : StrictMono φ := Nat.nth_strictMono hinf
    have hφr : ∀ t, R (φ t) = r := Nat.nth_mem_of_infinite hinf
    refine ⟨r, fun t => εt (φ t), fun t => hε (φ t), hlim.comp hφm.tendsto_atTop, fun t i r' => ?_⟩
    have := hR (φ t) i r'
    rw [hφr t] at this
    exact this

end ProperEqExtensive.KPP

open ProperEqExtensive Classical in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    (∀ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (εt : ℕ → ℝ),
      (∀ t, 0 < εt t ∧ εt t < 1) → Filter.Tendsto εt Filter.atTop (nhds 0) →
      (∀ t i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s) →
      G.IsProperEq (fun j => pureMixed ((r j).symm ⟨0, Fintype.card_pos⟩))) ∧
    ∃ (r : ∀ i, S i ≃ Fin (Fintype.card (S i))) (εt : ℕ → ℝ),
      (∀ t, 0 < εt t ∧ εt t < 1) ∧ Filter.Tendsto εt Filter.atTop (nhds 0) ∧
      ∀ t i (r' : S i ≃ Fin (Fintype.card (S i))),
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (Function.update r i r' j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s ≤
        ∑ s, (∏ j, (fun j (a : S j) => εt t ^ (r j a : ℕ) /
            ∑ k : Fin (Fintype.card (S j)), εt t ^ (k : ℕ)) j (s j)) * Φ s :=
  ProperEqExtensive.KPP.main G Φ hpot
