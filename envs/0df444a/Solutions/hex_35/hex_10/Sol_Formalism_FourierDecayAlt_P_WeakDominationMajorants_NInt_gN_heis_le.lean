-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.WeakDominationMajorants.NInt.gN_heis_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T21:01:06.599688+00:00
-- url     : https://prove2.me/submissions/977f3ca4-15a5-4d39-b715-93cc8c516d36

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_d5.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SandwichRhoAction
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_28.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfJqSmoothOfNnMaj
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Theorems.hex_ee.hex_65.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_entry_L
import Theorems.hex_f3.hex_0c.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_hcol_L
import Theorems.hex_d6.hex_50.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_hcol_F
import Theorems.hex_b1.hex_23.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_hcol_res
import Theorems.hex_98.hex_e7.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_hb_im
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_1f.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux5_entry_le_gN
import Theorems.hex_92.hex_d8.Thm_Formalism_FourierDecayAlt_P_Ux6_entry_le_gN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
open Matrix
open Matrix
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
open Matrix MeasureTheory Filter Topology
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
open Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WeakDominationMajorants Formalism.FourierDecayAlt.P.WeakDominationMajorants.NInt
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.B2x6
variable {k r' : ℕ}
namespace Formalism.FourierDecayAlt.P.WeakDominationMajorants.NInt
theorem _root_.solution (x : HPar k r') (n' : Mat k r') :
    1 + ‖x‖ ≤ 2 * gN (heis0 k r' x * ιLev k 1 r' n') := by
  have e1 : ‖(heis0 k r' x * ιLev k 1 r' n') (iL k r') (iL k r')‖ = 1 := by
    rw [entry_L, hcol_L, norm_one]
  have h1 : (1 : ℝ) ≤ gN (heis0 k r' x * ιLev k 1 r' n') := by
    have := Formalism.FourierDecayAlt.P.Ux6.entry_le_gN (heis0 k r' x * ιLev k 1 r' n') (iL k r') (iL k r')
    rwa [e1] at this
  have h0 : 0 ≤ gN (heis0 k r' x * ιLev k 1 r' n') := le_trans zero_le_one h1
  have h2 : ‖x.1‖ ≤ gN (heis0 k r' x * ιLev k 1 r' n') := by
    refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
    have := Formalism.FourierDecayAlt.P.Ux6.entry_le_gN (heis0 k r' x * ιLev k 1 r' n') (lv k r' i) (iL k r')
    have e : (heis0 k r' x * ιLev k 1 r' n') (lv k r' i) (iL k r') = x.1 i := by
      rw [entry_L]
      have e := congrFun (hcol_res x) i
      simp only [res] at e
      exact e
    rwa [e] at this
  have h3 : ‖x.2‖ ≤ gN (heis0 k r' x * ιLev k 1 r' n') := by
    have := Formalism.FourierDecayAlt.P.Ux6.entry_le_gN (heis0 k r' x * ιLev k 1 r' n') (iF k r') (iL k r')
    rw [entry_L, hcol_F] at this
    refine le_trans ?_ this
    calc ‖x.2‖ = |(hb k r' x.1 x.2).im| := by rw [hb_im, Real.norm_eq_abs]
      _ ≤ ‖hb k r' x.1 x.2‖ := Complex.abs_im_le_norm _
  have hx : ‖x‖ = max ‖x.1‖ ‖x.2‖ := Prod.norm_def x
  rw [hx]
  have := max_le h2 h3
  linarith
end Formalism.FourierDecayAlt.P.WeakDominationMajorants.NInt
