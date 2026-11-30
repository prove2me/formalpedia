-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.up_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:41:08.299054+00:00
-- url     : https://prove2.me/submissions/1d6e4b0c-145d-44b5-a475-e27373ec7c91

import Mathlib
import Definitions.hex_91.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StClosed
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Theorems.hex_96.hex_ce.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_bt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {K : Type*} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution {U : Matrix (Fin N) (Fin N) K} (h : Formalism.MainNotions.S.IsUpUni U) : U.det = 1 := by
  rw [Matrix.det_of_upperTriangular (M := U) (up_bt h)]
  exact Finset.prod_eq_one fun i _ => (h i i).2 rfl
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
