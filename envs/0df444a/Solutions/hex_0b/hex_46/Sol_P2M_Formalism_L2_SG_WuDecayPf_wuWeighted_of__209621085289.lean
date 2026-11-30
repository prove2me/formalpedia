-- Prove2me | solution 1 for P2M_Formalism_L2_SG_WuDecayPf_wuWeighted_of__209621085289
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:38:57.111135+00:00
-- url     : https://prove2.me/submissions/94db12dc-8302-414a-a95e-fc2ef8e02f2e

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_87.hex_ab.Thm_Formalism_L2_SG_WuDecayPf_muSOn
import Theorems.hex_08.hex_db.Thm_Formalism_L2_SG_WuDecayPf_wuWeighted_of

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
theorem _root_.solution (u : D.what₂.Word) (hD : WuDom X u) (hC : CoefWeighted X) : WuWeighted X u :=
  wuWeighted_of X u hD (muSOn X u) hC
end Formalism.L2.SG.WuDecayPf
