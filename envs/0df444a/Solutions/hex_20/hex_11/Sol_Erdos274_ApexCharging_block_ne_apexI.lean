-- Prove2me | solution 1 for Erdos274.ApexCharging.block_ne_apexI
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:33.255416+00:00
-- url     : https://prove2.me/submissions/688de582-3dd1-4728-87a2-b8d6defdf292

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_a1.hex_ac.Thm_Erdos274_ApexCharging_mem_shift_up
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
attribute [local simp] Erdos274.ExpWeight.W_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
variable [DecidableEq ι] {i j : ι} {t : ℕ}
namespace Erdos274.ApexCharging
theorem _root_.solution {H₀ : Set (ι → ℕ)} (hH₀ : IsAntichain (· ≤ ·) H₀)
    (hij : i ≠ j) {h h' : ι → ℕ} (hh' : h' ∈ H₀)
    (hD : h + Pi.single j 1 ∈ defect (up H₀) (Pi.single i t) (Pi.single j 1))
    {m : ℕ} (hm0 : 0 < m) (heq : h + Pi.single j 1 + Pi.single i m = h' + Pi.single i t) :
    False := by
  obtain ⟨g, hg, hle⟩ := mem_shift_up.1 hD.1.1
  have hc : ∀ k, g k + (Pi.single i t : ι → ℕ) k ≤ h k + (Pi.single j 1 : ι → ℕ) k :=
    fun k ↦ hle k
  have he : ∀ k, h k + (Pi.single j 1 : ι → ℕ) k + (Pi.single i m : ι → ℕ) k
      = h' k + (Pi.single i t : ι → ℕ) k :=
    fun k ↦ by simpa only [Pi.add_apply] using congrFun heq k
  have hgh : g ≤ h' := fun k ↦ by
    change g k ≤ h' k
    have h1 := hc k
    have h2 := he k
    simp only [Pi.single_apply] at h1 h2
    split_ifs at h1 h2 <;> omega
  have hne : g ≠ h' := by
    rintro rfl
    have h1 := hc i
    have h2 := he i
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1 h2
    omega
  exact hH₀ hg hh' hne hgh
end Erdos274.ApexCharging
