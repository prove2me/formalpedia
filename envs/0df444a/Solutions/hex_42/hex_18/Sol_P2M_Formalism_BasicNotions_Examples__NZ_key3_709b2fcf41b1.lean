-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_key3_709b2fcf41b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:19.863665+00:00
-- url     : https://prove2.me/submissions/c21d4128-5ba5-4a39-94a2-604bdebb62aa

import Definitions.hex_db.hex_69.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFullColIsom
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_15.hex_e6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ThetaFamilyAdmissibleThree
import Theorems.hex_51.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_thG_pos_f477f3df9771
import Theorems.hex_a6.hex_91.Thm_P2M_Formalism_BasicNotions_Examples__NZ_cj_ne_535975a71875
import Theorems.hex_df.hex_ae.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inner_self_ne_c131404db45c
import Theorems.hex_f2.hex_e0.Thm_P2M_Formalism_BasicNotions_Examples__NZ_cj_zero_dfa7c7635d0f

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
theorem _root_.solution (W W' : HSp D) (hW' : 0 < W'.rank) (Φ' : HG D →ₗ[ℂ] HG D) (φ' F : (⊤ : Submodule ℂ (HG D)))
    (h1 : inner ℂ (cj (HG D) (thG D W Φ' φ')) (F : HG D) ≠ 0) :
    ∃ Φ : HG D →ₗ[ℂ] HG D, inner ℂ (cj (HG D) (φ' : HG D)) (thG D W' Φ F) ≠ 0 := by
  have hF : (F : HG D) ≠ 0 := fun e => h1 (by rw [e, inner_zero_right])
  have hφ : (φ' : HG D) ≠ 0 := fun e => h1 (by
    have e' : φ' = 0 := Subtype.ext e
    rw [e', map_zero, cj_zero, inner_zero_left])
  refine ⟨(innerₛₗ ℂ (F : HG D)).smulRight (cj (HG D) (φ' : HG D)), ?_⟩
  rw [thG_pos D hW']
  show inner ℂ (cj (HG D) (φ' : HG D)) (inner ℂ (F : HG D) (F : HG D) • cj (HG D) (φ' : HG D)) ≠ 0
  rw [inner_smul_right]
  exact mul_ne_zero (inner_self_ne D hF) (inner_self_ne D (cj_ne hφ))
end Formalism.BasicNotions.Examples₂.NZ
