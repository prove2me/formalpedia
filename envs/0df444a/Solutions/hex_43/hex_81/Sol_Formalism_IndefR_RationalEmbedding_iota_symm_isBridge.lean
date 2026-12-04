-- Prove2me | solution 1 for Formalism.IndefR.RationalEmbedding.iota_symm_isBridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:46:46.645435+00:00
-- url     : https://prove2.me/submissions/d657e39a-4343-4179-996d-bda20e4974fd

import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_dc.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InstExists
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Theorems.hex_5b.hex_69.Thm_Formalism_L2_SG_AdBridge_toHA_isBridge
import Theorems.hex_74.hex_fa.Thm_Formalism_L2_SG_Closed_adelic_isomorphism_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.RationalEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.IndefR.RationalEmbedding
theorem _root_.solution : Formalism.L2.SG.AdBridge.IsBridge (inst D) (iota D).symm :=
  Formalism.L2.SG.AdBridge.toHA_isBridge (inst D) (Formalism.L2.SG.Closed.adelic_isomorphism_statement (inst D)).1
end Formalism.IndefR.RationalEmbedding
