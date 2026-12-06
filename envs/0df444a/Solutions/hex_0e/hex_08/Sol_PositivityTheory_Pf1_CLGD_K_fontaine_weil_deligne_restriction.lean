-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.fontaine_weil_deligne_restriction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:40.85854+00:00
-- url     : https://prove2.me/submissions/e075a381-12ad-4078-a314-ace74a5589ce

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_16.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_WdRestrict
import Definitions.hex_15.hex_7e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocD
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_be.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_FontaineRestriction
import Theorems.hex_74.hex_d6.Thm_PositivityTheory_Pf1_CLGD_K_FontaineRestriction_wdRes_eq
import Theorems.hex_69.hex_54.Thm_PositivityTheory_Pf1_CLGD_K_FontaineRestriction_exists_resBridge
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_e7.Thm_PositivityTheory_Pf1_CLGD_WdRestrict_wdAt_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
namespace PositivityTheory.Pf1.CLGD.K
theorem _root_.solution : K6 := by
  intro E Ω _ _ _ _ _ X l a _ ι r _ P AI _ A w h w' h' O _ _ _ Bw hj hp
  obtain ⟨LL, Bw', hj', hc⟩ := FontaineRestriction.exists_resBridge (E' := X.M) Bw hj
  have e1 : (r.comp (Dec (F := E) A).subtype).comp (PositivityTheory.Pf1.CLGD.WdRestrict.resDec E A) =
      (r.comp (PositivityTheory.Pf1.CLGD.DescRes.resG E (E' := X.M))).comp (Dec (F := X.M) A).subtype :=
    MonoidHom.ext fun _ => rfl
  obtain ⟨h1, h2⟩ := PositivityTheory.Pf1.CLGD.WdRestrict.wdAt_res P ι Bw Bw' h h' hj hj' hc _ hp
  rw [e1] at h1 h2
  exact ⟨↥(OL LL), inferInstance, inferInstance, inferInstance, Bw', hj', h1,
    h2.trans (congrFun (FontaineRestriction.wdRes_eq h h').symm _)⟩
end PositivityTheory.Pf1.CLGD.K
