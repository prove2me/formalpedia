-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.frozen_V_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:57:17.227553+00:00
-- url     : https://prove2.me/submissions/b848a34d-c31a-4ba4-89c0-d0c60f0877b0

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Theorems.hex_cb.hex_00.Thm_Formalism_FourierDecayAlt_P_CutHL_AAv_congr_rows
import Theorems.hex_ba.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutHL_comm_AAv
import Theorems.hex_07.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutHL_y0_row_independent_of_tau
import Theorems.hex_cf.hex_79.Thm_Formalism_FourierDecayAlt_P_CutHL_y0_x0_esI_j_eq_zero_of_det_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates
namespace Formalism.FourierDecayAlt.P.CutHL
theorem _root_.solution : FrozenV := by
  intro A _ _ k r j hj Eu Z τ τ' ℓ γ hG hZ hτ hτ' hγ
  exact ⟨AAv_congr_rows Eu _ _ j _ ℓ (fun a ha => y0_row_independent_of_tau hj hZ hτ hτ' hγ a ha),
    comm_AAv Eu hG _ j hj ℓ (fun a ha => y0_x0_esI_j_eq_zero_of_det_ne_zero hj hZ hτ hγ a ha)⟩
end Formalism.FourierDecayAlt.P.CutHL
