-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HodgeO.oBC_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:42:56.790241+00:00
-- url     : https://prove2.me/submissions/d4f37471-4ba3-4ad5-a7bd-096b0cef9300

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeTransport
import Theorems.hex_36.hex_e1.Thm_P2M_GlobalTheory_CompanionTheory_HodgeO_wedge_of_bij__568e8fa40b91
import Theorems.hex_a1.hex_d9.Thm_GlobalTheory_CompanionTheory_HodgeO_low
import Theorems.hex_ea.hex_3f.Thm_GlobalTheory_CompanionTheory_HodgeO_coreSys
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeO
namespace GlobalTheory.CompanionTheory.HodgeO
theorem _root_.solution : DescentSt → LowSt → SysBCSt → PerfSt → SteinSt → H1StructureBundle → WedgeFieldSt → HopfSt → PerfectH1BaseChange →
    PerfectH2FromFibres → WedgeOfSt → OBCSt ∧ WedgeSt := by
  intro hD hL hS hP hSt hH1 hWF hHopf hPH1 hPH2 hWO
  refine ⟨?_, ?_⟩
  · intro R _ A _ g hA hg R' _ _ X' s' φ h
    have pr := hA.proper
    have sep : IsSeparated A.hom := inferInstance
    have sep' : IsSeparated s' := MorphismProperty.of_isPullback h sep
    obtain ⟨P, _, _, S, hPf⟩ := hP R A.left A.hom hA.smooth pr
    have hB := (coreSys hD hL hS hSt hH1 hWF hHopf hPH1 hPH2 hWO A g hA hg S hPf).1
    obtain ⟨S', m, hc⟩ := hS R R' A.left X' A.hom s' φ h sep P S
    obtain ⟨e₀, he₀⟩ := hB R' _ m
    have b₁ := (hL R _ _ _ _ (resSys A.hom S) (hD R A.left A.hom sep P S)).1
    have b₂ := (hL R' _ _ _ _ (resSys s' S') (hD R' X' s' sep' P S')).1
    let e₁ := LinearEquiv.ofBijective _ b₁
    let e₂ := LinearEquiv.ofBijective _ b₂
    refine ⟨(LinearEquiv.baseChange R R' _ _ e₁).trans (e₀.trans e₂.symm), fun c ↦ hc c _ ?_⟩
    refine (he₀ _).symm.trans ?_
    exact (e₂.apply_symm_apply _).symm
  · intro R _ A _ g hA hg
    have pr := hA.proper
    obtain ⟨P, _, _, S, hPf⟩ := hP R A.left A.hom hA.smooth pr
    have hW := (coreSys hD hL hS hSt hH1 hWF hHopf hPH1 hPH2 hWO A g hA hg S hPf).2
    have b := low hD hL R A hA S
    exact wedge_of_bij' (resSys A.hom S) b.1 b.2.1 hW
end GlobalTheory.CompanionTheory.HodgeO
