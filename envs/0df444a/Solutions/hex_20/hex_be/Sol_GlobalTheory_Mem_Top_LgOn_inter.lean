-- Prove2me | solution 1 for GlobalTheory.Mem.Top.LgOn.inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:10:26.491407+00:00
-- url     : https://prove2.me/submissions/16460f11-9fe2-4ce1-848b-4f4e07549afa

import Mathlib
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField IsDedekindDomain
variable {Δ : Pre → Type} {Sm : ∀ B : Pre, Fr B → Δ B → IntermediateField ℚ ℂ → Prop} {K : Ctx}
namespace GlobalTheory.Mem.Top
namespace LgOn
theorem _root_.solution {p q : ∀ B : Base, Fr B.toPre → Δ B.toPre → TwDat B → Prop} (hp : LgOn Sm K p) (hq : LgOn Sm K q) :
    LgOn Sm K fun B f δ T => p B f δ T ∧ q B f δ T := by
  classical
  obtain ⟨a, b, c, d, h1, h2, h3⟩ := hp
  obtain ⟨a', b', c', d', h1', h2', h3'⟩ := hq
  refine ⟨fun B f δ F => a B f δ F ∪ a' B f δ F, fun B f δ F G => b B f δ F G ∪ b' B f δ F G,
    fun B f δ F G l => c B f δ F G l ∪ c' B f δ F G l, fun B f δ F G X => d B f δ F G X ∪ d' B f δ F G X,
    fun B f δ F z hz => (Finset.mem_union.1 hz).elim (h1 B f δ F z) (h1' B f δ F z),
    fun B f δ F G X z hz => (Finset.mem_union.1 hz).elim (h2 B f δ F G X z) (h2' B f δ F G X z),
    fun B f δ T hO hS hH hP hA => ⟨?_, ?_⟩⟩
  · exact h3 B f δ T hO hS ⟨fun z hz => hH.1 z (Finset.mem_union_left _ hz), fun z hz => hH.2 z (Finset.mem_union_left _ hz)⟩
      (Finset.subset_union_left.trans hP) fun w v hv h => hA w v hv (Finset.mem_union_left _ h)
  · exact h3' B f δ T hO hS ⟨fun z hz => hH.1 z (Finset.mem_union_right _ hz), fun z hz => hH.2 z (Finset.mem_union_right _ hz)⟩
      (Finset.subset_union_right.trans hP) fun w v hv h => hA w v hv (Finset.mem_union_right _ h)
end LgOn
end GlobalTheory.Mem.Top
