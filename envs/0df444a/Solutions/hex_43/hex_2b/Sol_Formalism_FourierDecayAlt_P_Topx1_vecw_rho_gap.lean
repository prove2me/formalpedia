-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_rho_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:08:38.530332+00:00
-- url     : https://prove2.me/submissions/53f728cc-38cb-4582-a369-0eaa4e9922d5

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_d5.hex_2c.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_rho_bounds
import Theorems.hex_0e.hex_32.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_u_mono
import Theorems.hex_da.hex_ae.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_rho_int
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {Q : M.Par} (h : Q.OK) (π : M.Ty Q) {i j : ℕ} (hi : i ∈ Icc 1 (Q.k - 1))
    (hj : j ∈ Icc 1 (Q.k - 1)) (hij : i < j) : ∃ N : ℕ, M.rho Q π i - M.rho Q π j = N + 1 := by
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  obtain ⟨a, ha⟩ := vecw_rho_int h π hi
  obtain ⟨b, hb⟩ := vecw_rho_int h π hj
  have b1 := (vecw_rho_bounds h π hi).1
  have b2 := (vecw_rho_bounds h π hj).2
  have hlo : Q.lo i = max (Q.u (i + 1)) (Q.u' (i + 1)) + 1 / 2 := rfl
  have hhi : Q.hi j = min (Q.u j) (Q.u' j) - 1 / 2 := rfl
  have m1 := le_max_left (Q.u (i + 1)) (Q.u' (i + 1))
  have m2 := min_le_left (Q.u j) (Q.u' j)
  have hmono : Q.u (i + 1 + (j - (i + 1))) ≤ Q.u (i + 1) := vecw_u_mono h (by omega) (j - (i + 1)) (by omega)
  have hj2 : i + 1 + (j - (i + 1)) = j := by omega
  rw [hj2] at hmono
  have hd : (1 : ℝ) ≤ (a : ℝ) - b := by linarith
  have hd' : (1 : ℤ) ≤ a - b := by exact_mod_cast hd
  refine ⟨(a - b - 1).toNat, ?_⟩
  have e1 : ((a - b - 1).toNat : ℤ) = a - b - 1 := Int.toNat_of_nonneg (by omega)
  have e2 : (((a - b - 1).toNat : ℕ) : ℝ) = (a : ℝ) - b - 1 := by exact_mod_cast e1
  rw [e2]
  linarith
end Formalism.FourierDecayAlt.P.Topx1
