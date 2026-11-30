-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.poly_pad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:39:59.080503+00:00
-- url     : https://prove2.me/submissions/467331b7-3ddc-403c-9fa9-4a49229b8562

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] (m n : ℕ) (hmn : m < n) (t : A) (a : ℕ → A) (Y : ℂ) :
    ∑ j ∈ range n, Y ^ j • (if j < m then a j else if j = m then t else 0) = Y ^ m • t + ∑ j ∈ range m, Y ^ j • a j := by
  have h1 : ∑ j ∈ range n, Y ^ j • (if j < m then a j else if j = m then t else 0) =
      ∑ j ∈ range (m + 1), Y ^ j • (if j < m then a j else if j = m then t else 0) := by
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [mem_range] at hj ⊢
      omega
    · intro j hj hj'
      simp only [mem_range] at hj hj'
      rw [if_neg (by omega), if_neg (by omega), smul_zero]
  rw [h1, Finset.sum_range_succ, if_neg (lt_irrefl m), if_pos rfl, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)]
end Formalism.FourierDecayAlt.P.NFx3
