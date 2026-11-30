-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_thetaFamily_admissible_two_959026b380ba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:11.111336+00:00
-- url     : https://prove2.me/submissions/b64a325e-e609-4ced-82b0-2d276a32c7ec

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_a6.hex_91.Thm_P2M_Formalism_BasicNotions_Examples__NZ_cj_ne_535975a71875
import Theorems.hex_df.hex_ae.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_self_ne_c131404db45c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.Inhab NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Classical.propDecidable
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : Formalism.MainNotions.CayleySignature.LiftParameterConditions D (thetaG D) := fun P _ π hπ _ => by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff π).mp hπ.2.1
  exact ⟨φ, hφ, ⟨cj (HG D) φ, trivial⟩, trivial,
    Or.inr ⟨rfl, inner_self_ne D (cj_ne h0)⟩⟩
end Formalism.BasicNotions.Examples₂.NZ
