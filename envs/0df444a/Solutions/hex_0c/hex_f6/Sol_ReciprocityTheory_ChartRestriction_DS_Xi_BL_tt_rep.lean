-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.BL.tt_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:16:55.57263+00:00
-- url     : https://prove2.me/submissions/fe13f31d-a998-4016-b494-2a369933f3fe

import Definitions.hex_24.hex_88.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_InvSqrtTwoMulSelf
import Definitions.hex_1d.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_LevelDeterminantOfTriangularChange
import Theorems.hex_87.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_exists_su
import Theorems.hex_93.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_sum_su
import Theorems.hex_6d.hex_2c.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_lv_smul
import Theorems.hex_2f.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_lv_sum
import Theorems.hex_f2.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_levelEmbedding_fixes_firstVector
import Theorems.hex_64.hex_f9.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_io_phi_su
import Theorems.hex_dd.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_tt_su
import Theorems.hex_c4.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_tt_00
import Theorems.hex_50.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_triangularCoeff_firstColumn_zero
import Theorems.hex_e9.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_tt_0su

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
variable {k r' : ℕ}
variable (τ : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℂ)
namespace ReciprocityTheory.ChartRestriction.DS.Xi.BL
theorem _root_.solution (m κ : Mat k r') (hrep : ∀ a, m *ᵥ phiV k r' a = ∑ b, τ b a • (κ *ᵥ phiV k r' b))
    (a : Fin (1 + r' + 1)) :
    ιLev k 1 r' m *ᵥ phiV k (1 + r') a = ∑ b, tt τ b a • (ιLev k 1 r' κ *ᵥ phiV k (1 + r') b) := by
  by_cases ha : a.val = 0
  · have ha0 : a = 0 := Fin.ext ha
    subst ha0
    rw [levelEmbedding_fixes_firstVector, sum_su, tt_00, levelEmbedding_fixes_firstVector, one_smul]
    rw [Finset.sum_eq_zero fun b _ => by rw [triangularCoeff_firstColumn_zero τ (su b) (by simp [su]), zero_smul], add_zero]
  · obtain ⟨a', rfl⟩ := exists_su a ha
    rw [io_phi_su, hrep a', lv_sum, sum_su, tt_0su, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tt_su, io_phi_su, lv_smul]
end ReciprocityTheory.ChartRestriction.DS.Xi.BL
