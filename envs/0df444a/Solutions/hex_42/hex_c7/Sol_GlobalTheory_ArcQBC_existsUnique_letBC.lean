-- Prove2me | solution 1 for GlobalTheory.ArcQBC.existsUnique_letBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:08:35.32152+00:00
-- url     : https://prove2.me/submissions/124cd43c-4d9c-4c38-86d0-88150b88c33c

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Theorems.hex_85.hex_1d.Thm_GlobalTheory_ArcQBC_pmaps_unique
import Theorems.hex_38.hex_1d.Thm_GlobalTheory_ArcQBC_pmaps_of_val
import Theorems.hex_18.hex_ca.Thm_GlobalTheory_ArcQBC_letBC_iff
import Theorems.hex_81.hex_ad.Thm_GlobalTheory_ArcQBC_dual_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e5.hex_a1.Thm_GlobalTheory_ConstPoint_exists_gtPt_through
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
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
noncomputable section
open GlobalTheory GlobalTheory.ArcQBC
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
variable {A A' : Type} [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A'] {f : A →+* A'} {D₀ : DegPre A}
  {D₁ : DegPre A'} (p : IsPullDeg f D₀ D₁)
namespace GlobalTheory.ArcQBC
theorem _root_.solution (hG : GlobalFnsSt) (ν : GtPt D₀ (epsR A)) : ∃! ν', LetBC p ν ν' := by
  have gp := pull_grp p
  obtain ⟨g, hg⟩ := ConstPoint.exists_gtPt_through hG gp p.w_gen p.xe.toAddMonoidHom p.c_pr
    (T := epsR A) (T' := epsR A') (spMap (dualMap f)) (dual_base f) ν
  refine existsUnique_of_exists_of_unique ⟨g, (letBC_iff p _ _).2 ⟨(hg 0).1 2, fun χ => ⟨(hg χ).1,
    pmaps_of_val p.w_gen D₀.P.isLB D₁.P.isLB (hg χ).1 (g.isGen χ) (ν.isGen _) fun y J J' hJ hJ' =>
      (hg χ).2 _ (𝟙 _) y J J' hJ hJ'⟩⟩⟩ fun g₁ g₂ h₁ h₂ => ?_
  rw [letBC_iff] at h₁ h₂
  obtain ⟨b₁, s₁, _, _, _⟩ := g₁
  obtain ⟨b₂, s₂, _, _, _⟩ := g₂
  obtain rfl : b₁ = b₂ :=
    Over.OverMorphism.ext (gp.1.hom_ext (h₁.1.trans h₂.1.symm) ((Over.w b₁).trans (Over.w b₂).symm))
  obtain rfl : s₁ = s₂ := funext fun χ => pmaps_unique D₀.P.isLB (h₁.2 χ).2 (h₂.2 χ).2
  rfl
end GlobalTheory.ArcQBC
