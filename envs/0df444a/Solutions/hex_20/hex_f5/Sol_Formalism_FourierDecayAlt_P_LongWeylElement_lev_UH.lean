-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LongWeylElement.lev_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T21:35:16.510456+00:00
-- url     : https://prove2.me/submissions/2736a2a3-8d30-4638-95ad-66e844e1fa43

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_e4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianLeviVectorBaseOrthogonal
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Theorems.hex_7b.hex_ab.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_mul
import Theorems.hex_58.hex_53.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_t_w0comm
import Theorems.hex_b4.hex_3a.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_conjT
import Theorems.hex_c8.hex_b1.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_lev_inj
import Theorems.hex_db.hex_18.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_Hpk_eq
import Theorems.hex_8d.hex_8c.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_long_weyl_element_sq_one
import Theorems.hex_d0.hex_5f.Thm_Formalism_FourierDecayAlt_P_B2x2_lev_mul
import Theorems.hex_6c.hex_ba.Thm_Formalism_FourierDecayAlt_P_B2x3_Hpk_eq
import Theorems.hex_d5.hex_3d.Thm_Formalism_FourierDecayAlt_P_B2x5_lev_mul
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_c7.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x9_lev_mul
import Theorems.hex_8e.hex_2e.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_eq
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
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.REAL
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LongWeylElement
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r' : ℕ}
namespace Formalism.FourierDecayAlt.P.LongWeylElement
theorem _root_.solution (g : Mat k r') : ιLev k 1 r' g ∈ GV k (1 + r') ↔ g ∈ GV k r' := by
  show (ιLev k 1 r' g)ᴴ * Hpk k (1 + r') * ιLev k 1 r' g = Hpk k (1 + r') ↔ gᴴ * Hpk k r' * g = Hpk k r'
  have key : (ιLev k 1 r' g)ᴴ * Hpk k (1 + r') * ιLev k 1 r' g = w0 k r' 1 * ιLev k 1 r' (gᴴ * Hpk k r' * g) := by
    rw [lev_conjT, Hpk_eq, ← Matrix.mul_assoc, ← t_w0comm k r' 1 gᴴ]
    simp only [Matrix.mul_assoc, ← lev_mul]
  rw [key, Hpk_eq]
  constructor
  · intro h
    apply lev_inj
    have := congrArg (fun M => w0 k r' 1 * M) h
    simpa only [← Matrix.mul_assoc, long_weyl_element_sq_one, Matrix.one_mul] using this
  · intro h
    rw [h]
end Formalism.FourierDecayAlt.P.LongWeylElement
