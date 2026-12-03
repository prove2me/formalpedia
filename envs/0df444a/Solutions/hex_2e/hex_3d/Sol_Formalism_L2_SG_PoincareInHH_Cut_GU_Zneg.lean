-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.GU.Zneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:25:13.586185+00:00
-- url     : https://prove2.me/submissions/9188c0ae-ba35-495d-a25f-c6940523c51f

import Mathlib
import Definitions.hex_d6.hex_75.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuDefs
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKuProj
import Theorems.hex_ac.hex_82.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.PoincareInHH.Cut.GU
open Formalism.L2.SG.Pf.Level
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.PoincareInHH.Cut.GU
theorem _root_.solution {t : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (h : ZMod' X.B.I X.B.g t) :
    ZMod' X.B.I X.B.g (-t) := by
  have := Formalism.L2.SG.Pf.unitaryCongruence.Z_sub X.B.I X.B.g (Formalism.L2.SG.Pf.unitaryCongruence.Z_zero X.B.I X.B.g) h
  rwa [zero_sub] at this
end Formalism.L2.SG.PoincareInHH.Cut.GU
