-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.level_of_close_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:32:15.450371+00:00
-- url     : https://prove2.me/submissions/5954df50-fbc0-49f5-836e-93f855aa1d4c

import Mathlib
import Definitions.hex_e8.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseCong
import Definitions.hex_9b.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SkewHermitianApproximation
import Theorems.hex_2d.hex_0b.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_Lf_step
import Theorems.hex_70.hex_47.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_Kg
import Theorems.hex_88.hex_9c.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_fmat_eq
import Theorems.hex_4f.hex_39.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_C_mul_left
import Theorems.hex_ae.hex_81.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_C_mul_right
import Theorems.hex_d1.hex_19.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_D_exists
import Theorems.hex_26.hex_3a.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_Lf_lower
import Theorems.hex_64.hex_91.Thm_Formalism_L2_SG_Pf_Tau_TraceIntegralityAlt_Lf_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution : KgOfClose := by
  intro D X x g hg
  obtain ⟨d₁, hd₁, H₁⟩ := Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.Lf_upper X.B.I
  obtain ⟨d₂, hd₂, H₂⟩ := Formalism.L2.SG.Pf.Tau.TraceIntegralityAlt.Lf_lower X.B.I
  obtain ⟨mP, hmP, hP⟩ := cg_D_exists (X.B.I.fmat x⁻¹ * Bf X)
  obtain ⟨mQ, hmQ, hQ⟩ := cg_D_exists (Bf' X)
  refine ⟨g * d₁ * d₂ * mQ * mP,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg hd₁) hd₂) hmQ) hmP, fun y hy => ?_⟩
  have hΔ : cg_C (IntAf X.B.I.F X.B.I.E) (g * d₁ * d₂) (X.B.I.fmat (x⁻¹ * y) - 1) := by
    rw [cg_fmat_eq X x y]
    exact cg_C_mul_right (cg_C_mul_left hP hy) hQ
  exact cg_Kg X.B.I _ g fun y' hy' => cg_Lf_step X.B.I H₁ H₂ hΔ y' hy'
end Formalism.L2.SG.Pf.SlabNDensePf
