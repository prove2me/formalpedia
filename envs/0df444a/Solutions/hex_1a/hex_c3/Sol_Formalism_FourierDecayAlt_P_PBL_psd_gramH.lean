-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.psd_gramH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:42:45.953595+00:00
-- url     : https://prove2.me/submissions/f471460a-4b61-4f8a-a7e5-8445620d2180

import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
import Theorems.hex_31.hex_52.Thm_Formalism_FourierDecayAlt_P_PBL_qf_gramH
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_4e.hex_2c.Thm_Formalism_FourierDecayAlt_P_PBA_psd_iff_qf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution (Y : Finset α) (h : α → H) : TB.PSDOn Y (gramH h) := by
  rw [PBA.psd_iff_qf]
  refine ⟨fun P _ Q _ => (inner_conj_symm (𝕜 := ℂ) (h P) (h Q)).symm, fun c => ?_⟩
  rw [qf_gramH]
  exact inner_self_nonneg (𝕜 := ℂ)
end Formalism.FourierDecayAlt.P.PBL
