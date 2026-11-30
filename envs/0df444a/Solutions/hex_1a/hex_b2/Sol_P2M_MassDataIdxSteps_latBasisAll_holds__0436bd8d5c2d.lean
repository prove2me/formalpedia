-- Prove2me | solution 1 for P2M_MassDataIdxSteps_latBasisAll_holds__0436bd8d5c2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:58:43.215678+00:00
-- url     : https://prove2.me/submissions/1ea14719-fe24-49a9-aea5-e0b8a40bd2b6

import Mathlib
import Definitions.hex_51.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstEmbeddingAlgebraMap
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
import Theorems.hex_f4.hex_fe.Thm_MassDataIdxSteps_denseF_holds
import Theorems.hex_90.hex_05.Thm_MassDataIdxSteps_epsLat_holds
import Theorems.hex_bb.hex_98.Thm_MassDataIdxSteps_approx_of
import Theorems.hex_a0.hex_a9.Thm_MassDataIdxSteps_denom_holds
import Theorems.hex_ae.hex_5b.Thm_MassDataIdxSteps_latBasisAll_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
namespace MassDataIdxSteps
theorem _root_.solution : LatBasisAll X p :=
  latBasisAll_of_parts X p (fun θ hθ => denom_holds X p θ hθ)
    (fun θ hθ => approx_of X p θ hθ (denseF_holds X p) (epsLat_holds X p θ))
end MassDataIdxSteps
