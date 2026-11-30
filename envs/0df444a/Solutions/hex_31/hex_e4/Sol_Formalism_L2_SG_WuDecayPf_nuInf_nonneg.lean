-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.nuInf_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:34:26.185292+00:00
-- url     : https://prove2.me/submissions/213709d5-1bc4-4cc7-bae2-56e655213ddf

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_73.hex_e9.Thm_P2M_Formalism_L2_SG_WuDecayPf_normInf_nonneg__19724dd81ef0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (u : D.what₂.Word) (x : X.B.I.Ginf) : 0 ≤ nuInf X u x :=
  Real.iInf_nonneg fun _ => normInf_nonneg' X _
end Formalism.L2.SG.WuDecayPf
