-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf.resT_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:10:04.757452+00:00
-- url     : https://prove2.me/submissions/45122d5e-c436-45e0-9e84-c04578fafa8a

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_d1.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoS
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionMapComm
import Definitions.hex_1e.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviElt
import Theorems.hex_2a.hex_77.Thm_Formalism_L2_SG_Pf_NormSteps_LeviOntoSPf_LeviEltPf_resT_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Matrix Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf
open Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
namespace Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
theorem _root_.solution (v : TR.Pl) {x y : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (hx : x ∈ IntAf X.B.I.F X.B.I.E)
    (hy : y ∈ IntAf X.B.I.F X.B.I.E) : resT TR v (x - y) = resT TR v x - resT TR v y := by
  rw [resT_of_mem TR v (sub_mem hx hy), resT_of_mem TR v hx, resT_of_mem TR v hy, ← map_sub]; rfl
end Formalism.L2.SG.Pf.NormSteps.LeviOntoSPf.LeviEltPf
