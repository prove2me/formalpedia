-- Prove2me | solution 1 for GlobalTheory.ConjDualPair.rt_inv_phiA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:43.641777+00:00
-- url     : https://prove2.me/submissions/ad665abb-fbc4-4143-a964-829c95ee57cb

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspContragredientIsCMConjTwistOfPairedInvTransp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.ConjDualPair
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
namespace GlobalTheory.ConjDualPair
theorem _root_.solution (f : Sm L a) : rt L a (phiA L a)⁻¹ (rt L a (phiA L a) f) = f := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
end GlobalTheory.ConjDualPair
