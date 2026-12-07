-- Prove2me | solution 2 for GlobalTheory.JR.NormalFormL.vecMul_Bm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:21.442183+00:00
-- url     : https://prove2.me/submissions/d9da3634-3c8f-4e5e-9593-71251c62af2a

import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_44.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisBorderedMatrixNormalFormInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.NormalFormL
variable {k : Type} [Field k] {r : ℕ}
theorem solution (Y : Gl r k) : Y.2.2.1 ᵥ* Bm Y = (inv Y).2.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
