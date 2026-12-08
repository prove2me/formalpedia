-- Prove2me | solution 1 for GlobalTheory.PerQ.Model.span_rowVal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T03:59:44.542844+00:00
-- url     : https://prove2.me/submissions/de0adb03-f8cc-4550-87ea-9cbf4e815aca

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_7a.hex_4e.Thm_GlobalTheory_PerQ_Model_rowVal_rowForm_iff
import Theorems.hex_9f.hex_ce.Thm_GlobalTheory_PerQ_Model_span_toMtP
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_79.hex_b9.Thm_Formalism_MainNotions_DIV_Ev_ge
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.KerRat
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.PerQ.Model
theorem _root_.solution (h : I.Ok) (u : B.Word) (a : I.ι) : Submodule.span ℂ {G | RowVal I l u a G} = ⊤ := by
  have h1 := congrArg (Submodule.map (mtE I l h u a).toLinearMap) (span_toMtP I a)
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range] at h1
  refine eq_top_iff.2 (h1.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact (rowVal_rowForm_iff I l h u a z.1).2 z.2
end GlobalTheory.PerQ.Model
