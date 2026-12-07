-- Prove2me | solution 2 for GlobalTheory.ConjDualPair.rt_inv_phiA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:54.194332+00:00
-- url     : https://prove2.me/submissions/e5d58662-0420-4451-a213-ce4250178f89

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
theorem solution (f : Sm L a) : rt L a (phiA L a)⁻¹ (rt L a (phiA L a) f) = f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
