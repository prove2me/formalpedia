-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.isType_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:02:36.937591+00:00
-- url     : https://prove2.me/submissions/a5c4dae7-2bee-4e4e-9b0e-5d70fd28c01b

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_88.hex_d2.Thm_Formalism_FourierDecayAlt_P_JCTx5_capRep_lift
import Theorems.hex_46.hex_43.Thm_Formalism_FourierDecayAlt_P_JCTx5_frame_lift
import Theorems.hex_30.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_JCTx5_continuous__Lev_c1145ca8eab2
import Theorems.hex_90.hex_18.Thm_Formalism_FourierDecayAlt_P_JCTx5_uw_onto
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_2f.hex_83.Thm_PI_QnLevBasicsW_level_group_homomorphism
import Theorems.hex_0c.hex_69.Thm_PI_QnLevBasicsW_level_group_unitary_weyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k i r' : ℕ}
variable {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution (z : Fin (2 * r' + k + 1) → ℂ) (π0 : Mx k (i + r') → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ)
    (h0 : IsType k (i + r') (liftVec k i r' z) π0 u) :
    IsType k r' z (fun y => π0 (ιLev k i r' y)) u := by
  obtain ⟨hnt, hrep, hcont, huni, hirr, hcap⟩ := h0
  have hmem : ∀ y ∈ UWset k r' z, ιLev k i r' y ∈ UWset k (i + r') (liftVec k i r' z) :=
    fun y hy => PI.QnLevBasicsW.level_group_unitary_weyl k i r' z y hy
  refine ⟨hnt, ⟨?_, fun a ha b hb => ?_⟩, ?_, fun h hh v => huni _ (hmem h hh) v, fun S hS => hirr S ?_, ?_⟩
  · show π0 (ιLev k i r' 1) = 1
    rw [(PI.QnLevBasicsW.level_group_homomorphism k i r').1]; exact hrep.1
  · show π0 (ιLev k i r' (a * b)) = (π0 (ιLev k i r' a)).comp (π0 (ιLev k i r' b))
    rw [(PI.QnLevBasicsW.level_group_homomorphism k i r').2]; exact hrep.2 _ (hmem a ha) _ (hmem b hb)
  · exact hcont.comp continuous_ιLev.continuousOn (fun y hy => hmem y hy)
  · intro h hh v hv
    obtain ⟨y, hy, rfl⟩ := uw_onto z h hh
    exact hS y hy v hv
  · intro Bs hBs w v
    rw [← capRep_lift]
    exact hcap _ (frame_lift z Bs hBs) w v
end Formalism.FourierDecayAlt.P.JCTx5
