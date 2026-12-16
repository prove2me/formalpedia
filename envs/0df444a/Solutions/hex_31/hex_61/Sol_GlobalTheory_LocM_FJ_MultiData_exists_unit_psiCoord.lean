-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.MultiData.exists_unit_psiCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:19:10.128882+00:00
-- url     : https://prove2.me/submissions/ad339c32-c4ed-4533-b62e-bbc276f9cd44

import Mathlib
import Definitions.hex_8c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyMultiWitOfArcWit
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
import Definitions.hex_d7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ArcClauseOfNotFrac
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPsiCoord
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_1d.hex_b2.Thm_GlobalTheory_DegActCompare_generic_le
import Theorems.hex_cc.hex_6e.Thm_GlobalTheory_FrameUnif_ThetaPtEx_exists_chart_top
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_93.hex_e4.Thm_GlobalTheory_PsiCoordLocal_exists_chart_top
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_PsiCoordLocal_generic_le
import Theorems.hex_eb.hex_a2.Thm_GlobalTheory_PsiCoordLocal_toOpen_top_bijective
import Theorems.hex_93.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_exists_chart_top
import Theorems.hex_95.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_chart_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.LocM.FJ
open GlobalTheory.Toroidal
open GlobalTheory.ArcQ (Wit LieImg)
open Formalism.MainNotions.DIV.Cons (intO)
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ GlobalTheory.LocM.FJ.MultiData
namespace GlobalTheory.LocM.FJ.MultiData
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] (D : Out.DegPre R) (χ : D.X)
    (h : PsiUnitOn D χ Set.univ) : ∃ v : Rˣ, PsiCoord D χ v := by
  obtain ⟨j, hj⟩ := GlobalTheory.PsiCoordLocal.exists_chart_top D χ
  have hh := GlobalTheory.PsiCoordLocal.generic_le D χ j hj
  obtain ⟨s, hs, e⟩ := h j ⊤ (isAffineOpen_top _) (Set.subset_univ _) hj hh
  obtain ⟨r, rfl⟩ := GlobalTheory.PsiCoordLocal.toOpen_top_bijective.2 s
  have hu : IsUnit r := (MulEquiv.isUnit_map
    (RingEquiv.ofBijective (Out.DegPre.toOpen (R := R) ⊤) GlobalTheory.PsiCoordLocal.toOpen_top_bijective).toMulEquiv).1 hs
  exact ⟨hu.unit, j, hj, hh, e⟩
end GlobalTheory.LocM.FJ.MultiData
