-- Prove2me | solution 1 for Formalism.L2.G.orderOf_zPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:51:06.295022+00:00
-- url     : https://prove2.me/submissions/accbc8b1-6fd7-4009-946a-828aa245200b

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G
open Formalism.FrobeniusOrbits Formalism.BasicNotions
namespace Formalism.L2.G
theorem _root_.solution (φ : Formalism.HC.Frame) (h : φ.MA) : orderOf (zPsi φ h) = orderOf h := by
  rw [← Subgroup.orderOf_coe]
  have : ((zPsi φ h : φ.Psi) : φ.GG) = MonoidHom.inr G0 φ.MA h := rfl
  rw [this]
  exact orderOf_injective _ (fun a b hab => (Prod.ext_iff.1 hab).2) h
end Formalism.L2.G
