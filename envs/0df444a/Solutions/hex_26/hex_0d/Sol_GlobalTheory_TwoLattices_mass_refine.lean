-- Prove2me | solution 1 for GlobalTheory.TwoLattices.mass_refine
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:52.825238+00:00
-- url     : https://prove2.me/submissions/c2965ad5-57eb-45f4-9c52-fc5ff19d68e5

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj
import Theorems.hex_9a.hex_ce.Thm_GlobalTheory_ClassPet_exists_cosetReps
import Theorems.hex_7b.hex_0e.Thm_GlobalTheory_TwoLattices_dsum_mul
import Theorems.hex_ad.hex_f6.Thm_GlobalTheory_TwoLattices_dsum_refine
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_TwoLattices_ind_left
import Theorems.hex_99.hex_3d.Thm_GlobalTheory_TwoLattices_ind_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
theorem solution (Δ : Subgroup G) {H H' : Subgroup G} (hle : H' ≤ H) (hne : H'.relIndex H ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ Γ : Subgroup G, Γ ≤ Δ → Cover Γ H' → dsum Γ H' (ind Δ H' 1) = n * dsum Γ H (ind Δ H 1) := by
  obtain ⟨F, h1, h2, -⟩ := exists_cosetReps hle hne
  refine ⟨(F.filter fun u => ∃ δ ∈ Δ, ∃ κ ∈ H', u = δ * 1 * κ).card, ?_, fun Γ hΓ hc => ?_⟩
  · obtain ⟨u, ⟨hu, hu'⟩, -⟩ := h2 1 H.one_mem
    exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hu, 1, Δ.one_mem, u, by simpa using hu', by simp⟩)
  rw [dsum_refine hle hc (fun γ => ind_left (hΓ γ.2)) (fun κ hκ => ind_right hκ) h1 h2, ← dsum_mul]
  congr 1
  funext g
  by_cases hg : ∃ δ ∈ Δ, ∃ κ ∈ H, g = δ * 1 * κ
  · obtain ⟨δ, hδ, κ, hκ, rfl⟩ := hg
    have e : ∑ u ∈ F, ind Δ H' 1 (κ * u) = ∑ u ∈ F, ind Δ H' 1 u := by
      choose! r hr hru using fun u (hu : u ∈ H) => h2 u hu
      have hm : ∀ u ∈ F, κ * u ∈ H := fun u hu => H.mul_mem hκ (h1 u hu)
      refine Finset.sum_bij (fun u _ => r (κ * u)) (fun u hu => (hr _ (hm u hu)).1) (fun a ha b hb e => ?_) (fun b hb => ?_)
        (fun u hu => ?_)
      · have h3 := (hr _ (hm a ha)).2
        have h4 := (hr _ (hm b hb)).2
        rw [e] at h3
        have := H'.mul_mem (H'.inv_mem h3) h4
        exact (hru b (h1 b hb) a ⟨ha, by simpa [mul_assoc] using this⟩).trans
          (hru b (h1 b hb) b ⟨hb, by simp [H'.one_mem]⟩).symm
      · have hb' : κ⁻¹ * b ∈ H := H.mul_mem (H.inv_mem hκ) (h1 b hb)
        refine ⟨r (κ⁻¹ * b), (hr _ hb').1, (hru _ (hm _ (hr _ hb').1) b ⟨hb, ?_⟩).symm⟩
        simpa [mul_assoc] using H'.inv_mem (hr _ hb').2
      · rw [← ind_right (hr _ (hm u hu)).2 (r (κ * u))]
        simp
    simp_rw [mul_one, mul_assoc, ind_left hδ]
    rw [e, ← one_mul κ, ind_right hκ]
    simp only [ind]
    rw [if_pos ⟨1, Δ.one_mem, 1, H.one_mem, by simp⟩, Finset.sum_boole, mul_one]
    simp only [mul_one]
  · rw [ind, if_neg hg, mul_zero]
    refine Finset.sum_eq_zero fun u hu => if_neg fun ⟨δ, hδ, κ, hκ, e⟩ => hg ⟨δ, hδ, κ * u⁻¹, H.mul_mem (hle hκ) (H.inv_mem (h1 u hu)), ?_⟩
    rw [← mul_assoc, ← e]; group
