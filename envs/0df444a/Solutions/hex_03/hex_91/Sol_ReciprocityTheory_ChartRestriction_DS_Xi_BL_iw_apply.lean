-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.BL.iw_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:09:42.96705+00:00
-- url     : https://prove2.me/submissions/0e46bdc4-ccdb-44ae-b855-4604a3ec4aec

import Definitions.hex_62.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_MatExtBvec
import Definitions.hex_24.hex_88.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_InvSqrtTwoMulSelf
import Theorems.hex_62.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_UH
import Theorems.hex_c2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_phi_iso
import Theorems.hex_de.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_mphi_li
import Theorems.hex_37.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hpk_conjT
import Theorems.hex_6e.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hpk_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Xi.BL
variable (k n : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Xi.BL
theorem _root_.solution (hIW : IW) (hk : 1 ≤ k) (m : Mat k n) (hm : m ∈ UH (Hpk k n)) :
    ∃ κ : Mat k n, κ ∈ GV k n ∧ κᴴ * κ = 1 ∧ ∃ τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, τ.BlockTriangular id ∧
      (∀ a, m *ᵥ phiV k n a = ∑ b, τ b a • (κ *ᵥ phiV k n b)) ∧
      ∀ l, ∏ j ∈ Finset.Iic l, ‖τ j j‖ ^ 2 = Ga k n l (fun a => m *ᵥ phiV k n a) := by
  obtain ⟨κ0, hκ0, τ, hτ, hrep, hprod⟩ := hIW k n (fun a => m *ᵥ phiV k n a) hk (mphi_li k n hk m hm)
    (fun a b => by
      show herm (Hpk k n) (m *ᵥ phiV k n a) (m *ᵥ phiV k n b) = 0
      rw [herm_UH _ _ hm, phi_iso k n hk])
  have hG : κ0ᴴ * Hpk k n * κ0 = Hpk k n := hκ0.1
  have hU : κ0ᴴ * κ0 = 1 := hκ0.2
  refine ⟨κ0 * Hpk k n, ?_, ?_, τ, hτ, fun a => ?_, hprod⟩
  · show (κ0 * Hpk k n)ᴴ * Hpk k n * (κ0 * Hpk k n) = Hpk k n
    rw [conjTranspose_mul, hpk_conjT]
    calc Hpk k n * κ0ᴴ * Hpk k n * (κ0 * Hpk k n) = Hpk k n * (κ0ᴴ * Hpk k n * κ0) * Hpk k n := by
          simp only [Matrix.mul_assoc]
      _ = Hpk k n := by rw [hG, hpk_mul, Matrix.one_mul]
  · rw [conjTranspose_mul, hpk_conjT]
    calc Hpk k n * κ0ᴴ * (κ0 * Hpk k n) = Hpk k n * (κ0ᴴ * κ0) * Hpk k n := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Matrix.mul_one, hpk_mul]
  · rw [show m *ᵥ phiV k n a = ∑ b, τ b a • (κ0 *ᵥ phiV' k n b) from hrep a]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold phiV'; rw [Matrix.mulVec_mulVec]
end ReciprocityTheory.ChartRestriction.DS.Xi.BL
