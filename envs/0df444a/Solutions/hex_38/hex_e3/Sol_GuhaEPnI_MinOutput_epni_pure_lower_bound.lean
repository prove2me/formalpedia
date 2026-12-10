-- Prove2me | solution 1 for GuhaEPnI.MinOutput.epni_pure_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T17:45:35.893363+00:00
-- url     : https://prove2.me/submissions/ec1e97d2-214d-4da6-9a1a-d8adf608e5a2

import Mathlib
import Definitions.hex_5c.hex_9e.Def_EntropyPhotonNumber
import Definitions.hex_20.hex_84.Def_GuhaEPnI_MinOutput_States
import Theorems.hex_e9.hex_6b.Thm_OAI_EntropyPhotonNumber_entropy_photon_number_inequality
import Theorems.hex_e8.hex_67.Thm_GuhaEPnI_MinOutput_gInv_properties
import Theorems.hex_1a.hex_55.Thm_GuhaEPnI_MinOutput_pure_entropy
open OAI.EntropyPhotonNumber
theorem solution (n : ℕ) (hn : 1 ≤ n) (η : ℝ)
    (hη : η ∈ Set.Icc 0 1) (K : ℝ) (hK : 0 ≤ K)
    (ρA ρB ρC : State n) (hA : GuhaEPnI.MinOutput.IsPure ρA)
    (hEA : FiniteEnergy ρA) (hEB : FiniteEnergy ρB)
    (hB : entropy ρB = (n : ℝ) * g K)
    (hC : IsBeamSplitterOutput η ρA ρB ρC) :
    (1 - η) * K ≤ gInv (entropy ρC / n) := by
  obtain ⟨hgInv_g, hg_gInv, hgInv_nonneg, hgInv_mono, -⟩ := GuhaEPnI.MinOutput.gInv_properties
  have h_epni := OAI.EntropyPhotonNumber.entropy_photon_number_inequality n hn ρA ρB ρC hEA hEB η hη hC
  rw [GuhaEPnI.MinOutput.pure_entropy n ρA hA] at h_epni
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hB' : entropy ρB / n = g K := by rw [hB]; field_simp
  rw [hB', hgInv_g K hK] at h_epni
  have hg0 : gInv (0:ℝ) = 0 := by
    have h1 : gInv (g 0) = 0 := hgInv_g 0 le_rfl
    have h2 : g (0:ℝ) = 0 := by simp [g]
    rw [h2] at h1; exact h1
  simp only [zero_div, hg0] at h_epni
  simpa using h_epni
