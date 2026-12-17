-- Prove2me | solution 1 for SwitchbackFLD.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:54:53.439894+00:00
-- url     : https://prove2.me/submissions/2a449271-13b4-456c-9cfc-8bf0e9b09caa

import Theorems.hex_71.hex_15.Thm_SwitchbackFLD_two_price_indistinguishable_populations
open SwitchbackFLD Filter Topology

theorem solution (V pstar q Γ d0 ρ ϵ0 H : ℝ) (hp : 0 < pstar ∧ pstar < V)
    (hq : 0 < q ∧ q < 1) (hΓ1 : Γ < 1) (hd0 : 0 < d0) (hρ : 0 < ρ) (hϵ0 : 0 < ϵ0)
    (hΓ0 : 0 < Γ) (hH : 1 ≤ H) (hϵ0small : ϵ0 < min pstar (V - pstar))
    (est : ℝ → ℝ → (T : ℕ) → (Fin T → ℝ) → (Fin T → ℝ) → (Fin T → ℝ) → ℝ) :
    ¬ AsympUnbiased (twoQ q) (InClass (twoS pstar) (twoQ q) V Γ d0 ρ ϵ0 H pstar)
        (fun P ϵ δ T ι => est ϵ δ T (fun j => twoS pstar ϵ (ι j))
          (fun j => totalSales (twoS pstar ϵ) (twoQ q) δ P ι (j + 1))
          (fun j => sameDaySales (twoS pstar ϵ) (twoQ q) δ P ι (j + 1)))
        (fun P => demandGradient P pstar) := by
  intro hest
  obtain ⟨c, hc, r, hr, pair⟩ := two_price_indistinguishable_populations V pstar q Γ d0 ρ ϵ0 H hp hq hΓ1 hd0 hρ hϵ0 hΓ0 hH hϵ0small
  obtain ⟨s, hs, unbiased⟩ := hest (c/2) (by positivity)
  let e := min r s / 2
  have he : 0 < e := by dsimp [e]; positivity
  have her : e < r := by dsimp [e]; linarith [min_le_left r s]
  have hes : e < s := by dsimp [e]; linarith [min_le_right r s]
  obtain ⟨P,Q,hP,hQ,sep,sales⟩ := pair e he her
  obtain ⟨_, L, hL, hLP⟩ := unbiased e he hes P hP
  obtain ⟨_, M, hM, hMQ⟩ := unbiased e he hes Q hQ
  have eq : L = M := by
    apply tendsto_nhds_unique _ hM
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ hδ hδ'
    have hC := fun ι t => (sales δ hδ hδ' ι t).1
    have hN := fun ι t => (sales δ hδ hδ' ι t).2
    simp only [hC,hN]
  subst M
  rw [abs_lt] at hLP hMQ
  rcases le_total (demandGradient P pstar) (demandGradient Q pstar) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at sep
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at sep
    linarith
