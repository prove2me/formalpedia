-- Prove2me | solution 1 for GlobalTheory.BCT.SplitCtMatch.twOrb_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:25.098369+00:00
-- url     : https://prove2.me/submissions/73ee03d4-b624-4122-929c-1cdb7f686710

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTermStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Theorems.hex_9a.hex_85.Thm_P2M_GlobalTheory_BCT_SplitCtMatch_twOrb_transport__ed54f09651e8
import Theorems.hex_be.hex_9a.Thm_GlobalTheory_BCT_SplitCtMatch_topEquivC_apply
import Theorems.hex_6b.hex_34.Thm_GlobalTheory_BCT_SplitCtMatch_toSub_top
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SplitCtMatch
namespace GlobalTheory.BCT.SplitCtMatch
theorem _root_.solution : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G), H = ⊤ →
    ∀ (K : Subgroup H) (δ : H) (f : H → ℂ),
    twOrb (MonoidHom.id H) K δ f = twOrb (MonoidHom.id G) (K.map H.subtype) (δ : G) (fun y => f (toSub H y)) := by
  intro G _ _ _ H hH K δ f
  refine twOrb_transport' (topEquivC H hH) _ _ K _ δ f _ (fun g => rfl) (fun g => ?_) (fun g => ?_)
  · rw [topEquivC_apply]
    exact (Subgroup.mem_map_iff_mem H.subtype_injective).symm
  · show f (toSub H (g : G)) = f g
    rw [toSub_top H hH]
end GlobalTheory.BCT.SplitCtMatch
