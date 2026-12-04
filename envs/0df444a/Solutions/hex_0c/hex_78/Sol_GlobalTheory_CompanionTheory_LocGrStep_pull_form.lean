-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.pull_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:18.372155+00:00
-- url     : https://prove2.me/submissions/a69fba25-41f4-4425-9678-8226abefc416

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Theorems.hex_14.hex_08.Thm_GlobalTheory_CompanionTheory_LocGrStep_cls_congr
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1
import Theorems.hex_05.hex_79.Thm_CrystallineSemistableComparison_Auxff_cls_congr
import Theorems.hex_06.hex_15.Thm_CrystallineSemistableComparison_CechClassBoundaries_cyc
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_e2.hex_df.Thm_GlobalTheory_CompanionTheory_GrPull_gr_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
namespace GlobalTheory.CompanionTheory.LocGrStep
theorem _root_.solution (Q : Poly Φ) {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T)
    (hc : E.GrConst Fil) (j q : ℕ) (r : ℤ) (hr : r = j + q) (I : Fin j → Fin d) (x : Φ.A.obj E.D)
    (hx : x ∈ (Fil q).S E.D) (a : CH.H (gr (Fl Fil E) r) j) (b : CH.H (gr Fil r) j)
    (ha : Rep (Fl Fil E r) (Fl Fil E (r + 1)) ((Cut.E1 E).form Cut.can I x) a)
    (hb : Rep (Fil r) (Fil (r + 1)) (E.form σ (Fin.succ ∘ I) x) b) :
    (CH.Mor.ofNatTrans (alpha Q Fil σ r)).pull j b = rho Q Fil σ r j a := by
  obtain ⟨f, hf, rfl, hv⟩ := ha
  obtain ⟨g, hg, rfl, hv'⟩ := hb
  have key := GlobalTheory.CompanionTheory.GrPull.gr_pull Q hF E σ hc j q r hr I x hx f g hv hv'
  exact (CrystallineSemistableComparison.P.mapH_cls _ j _ hg (CrystallineSemistableComparison.CechClassBoundaries.cyc _ _ hg)).trans
    ((cls_congr key.symm _ _).trans (CrystallineSemistableComparison.P.mapH_cls _ j _ hf (CrystallineSemistableComparison.CechClassBoundaries.cyc _ _ hf)).symm)
end GlobalTheory.CompanionTheory.LocGrStep
