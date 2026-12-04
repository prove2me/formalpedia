-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.fCoord_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:05:56.933407+00:00
-- url     : https://prove2.me/submissions/6b8207e4-9702-4f2a-9c9b-884876f1caf8

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_bf.hex_d2.Thm_Formalism_IndefR_Fock_Der_fCoord_smul
import Theorems.hex_b2.hex_ee.Thm_Formalism_IndefR_Fock_Der_twF_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution (BS : Matrix (Fin n) (Fin n) ℂ) (BT : Matrix (Fin m) (Fin m) ℂ) (pS pT : ℕ)
    (z : Matrix (Fin m) (Fin n) ℂ) (k : Fin m × Fin n) :
    fCoord BS BT pS pT ((1 / 2 : ℂ) • z) k = (1 / 2) * fCoord BS BT pS pT z k := by
  rw [fCoord_smul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, twF_ofReal]
end Formalism.IndefR.Fock.Der
