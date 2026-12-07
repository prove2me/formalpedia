-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhNe.sNe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:27.195694+00:00
-- url     : https://prove2.me/submissions/1aec056a-942a-4f66-9853-77619ca7c470

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
import Theorems.hex_ef.hex_e4.Thm_GlobalTheory_CompanionTheory_WhNe_pt_mem_plane
import Theorems.hex_18.hex_93.Thm_GlobalTheory_CompanionTheory_WhNe_indicator_unitSet_mem
import Theorems.hex_a4.hex_1b.Thm_GlobalTheory_CompanionTheory_WhNe_indicator_ball_mem
import Theorems.hex_ba.hex_d0.Thm_GlobalTheory_CompanionTheory_WhNe_whittaker_indicator_at_identity
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_1c.hex_bb.Thm_GroundTheory_LocalField_exists_unitFiltrationUnits_le_ker
import Theorems.hex_da.hex_ea.Thm_GroundTheory_LocalField_isOpen_unitFiltrationUnits
import Theorems.hex_1e.hex_ab.Thm_GroundTheory_LocalField_multHaar_unitFiltrationUnits_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhNe
namespace GlobalTheory.CompanionTheory.WhNe
theorem _root_.solution : Ad3.SchwartzSpaceL2.SNe := by
  intro F _ _ _ _ _ _ ψ hψ μ₁ μ₂ h₁ h₂
  have hc : Continuous (μ₁⁻¹ * μ₂) := by
    show Continuous fun x => (μ₁ x)⁻¹ * μ₂ x
    exact h₁.1.inv.mul h₂.1
  obtain ⟨n, hn⟩ := exists_unitFiltrationUnits_le_ker hc
  refine ⟨_, pt_mem_plane (indicator_unitSet_mem n) indicator_ball_mem, ?_⟩
  rw [whittaker_indicator_at_identity ψ hψ μ₁ μ₂ (fun h hh => hn hh)]
  have h0 : multHaar F (unitFiltrationUnits F n : Set Fˣ) ≠ 0 :=
    (isOpen_unitFiltrationUnits n).measure_ne_zero _ ⟨1, one_mem _⟩
  have ht := (multHaar_unitFiltrationUnits_lt_top (K := F) n).ne
  exact_mod_cast (ENNReal.toReal_pos h0 ht).ne'
end GlobalTheory.CompanionTheory.WhNe
