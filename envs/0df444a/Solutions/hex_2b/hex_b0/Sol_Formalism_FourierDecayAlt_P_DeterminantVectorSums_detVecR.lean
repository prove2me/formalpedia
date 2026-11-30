-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.DeterminantVectorSums.detVecR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:22:59.199392+00:00
-- url     : https://prove2.me/submissions/9482185d-e416-4e92-98c8-9b4848d72707

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_45.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorExpansion
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_a4.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarSumLemmas
import Theorems.hex_b4.hex_3e.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_sumT
import Theorems.hex_65.hex_ce.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_Tm_comm
import Theorems.hex_eb.hex_35.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_commute_qminor
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c3.hex_26.Thm_Formalism_FourierDecayAlt_P_Qx6_Tm_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DeterminantVectorSums
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
variable {A : Type} [Ring A] [Algebra ℂ A] {N : ℕ} (E : Fin (N + 1) → Fin (N + 1) → A)
namespace Formalism.FourierDecayAlt.P.DeterminantVectorSums
theorem _root_.solution (hE : GlRel E) (y : Fin (N + 1) → A) (hy : IsVec E y) (w : ℂ) (j : Fin (N + 1)) :
    qdet E w * y j = y j * qdet E w - ∑ l, Tch E (w - 1) j l * y l := by
  have h := sumT E hE w j j
  rw [if_pos rfl] at h
  rw [← h, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have hM : Commute (y j) (Tch E (w - 1) j l) := by
    refine Commute.smul_right (QuantumMinorCommutation.commute_qminor E _ _ _ _ (fun s s' => ?_)) _
    have := hy (j.succAbove s) (l.succAbove s') j
    rw [if_neg (Fin.succAbove_ne j s), sub_eq_zero] at this
    exact this.symm
  have hT : Tm E w j l * y j - y j * Tm E w j l = -y l := by
    rw [QuantumMinorCommutation.Tm_comm, hy, if_pos rfl]
  have hT' : Tm E w j l * y j = y j * Tm E w j l - y l := by
    rw [sub_eq_add_neg, ← hT]; abel
  rw [mul_assoc, hT', mul_sub, ← mul_assoc, ← hM.eq, mul_assoc]
end Formalism.FourierDecayAlt.P.DeterminantVectorSums
