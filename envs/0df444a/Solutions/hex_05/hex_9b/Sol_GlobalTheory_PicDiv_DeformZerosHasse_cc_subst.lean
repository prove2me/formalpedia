-- Prove2me | solution 1 for GlobalTheory.PicDiv.DeformZerosHasse.cc_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:47:29.863837+00:00
-- url     : https://prove2.me/submissions/44567ac4-cb9e-4f45-9c48-38a9ff30ea6d

import Mathlib
import Definitions.hex_c0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NewtonPowerSeriesSurjectiveLinearizationSolution
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Definitions.hex_9f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CcSubst
import Theorems.hex_e3.hex_8a.Thm_GlobalTheory_taylor_subst_first_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv GlobalTheory.PicDiv.DeformZerosHasse
variable {k J I : Type} [Field k] [Fintype J] [Fintype I]
namespace GlobalTheory.PicDiv.DeformZerosHasse
theorem _root_.solution (φ a : PowerSeries k) (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (φ.subst a : PowerSeries k) = PowerSeries.constantCoeff φ :=
  (GlobalTheory.taylor_subst_first_order k φ a 0 1 le_rfl ha).1
end GlobalTheory.PicDiv.DeformZerosHasse
