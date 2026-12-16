-- Prove2me | solution 1 for GlobalTheory.PetDef.aeDom_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:44:40.334725+00:00
-- url     : https://prove2.me/submissions/9d02ecca-acca-4104-a43c-317c06690278

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_7b.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadLeaves
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoreGoodMatch
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_LocClauseOfUnifPlaces
import Definitions.hex_c9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelMulArchimedeanMemNhdsStatement
import Definitions.hex_7f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfRestrictionsVanishStatement
import Definitions.hex_5d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdZeroOfPetAt
import Theorems.hex_93.hex_b0.Thm_GlobalTheory_PetDef_dictLoc_of_good
import Theorems.hex_ae.hex_7c.Thm_GlobalTheory_PetDef_muUnit_one
import Theorems.hex_ee.hex_ef.Thm_GlobalTheory_PetDef_adelAut_good
import Theorems.hex_57.hex_22.Thm_Formalism_L2_Pj_aeDom_of_aut
import Theorems.hex_46.hex_30.Thm_Formalism_L2_Pj_quotSupp_of
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_FinalJoin2_volPairEx_and_finVol
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop
open GlobalTheory.AllWt (Psi wtOf cuspOn latOn normOn petOn GoodOn GoodW bergOn framesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.PetDef
open MeasureTheory Formalism.L2.Theta Formalism.BasicNotions.TH ReciprocityTheory.ChartRestriction.G.FD Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Topology TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Core D} {j : ℕ}
namespace GlobalTheory.PetDef
theorem _root_.solution (Y : Deep T j) {e : ℕ} {o : ℝ} (h : Y.Good e o) (σ : Y.d.c₂.F →+* ℂ) (hσ : GoodEmb Y.d.c₂ σ) :
    AeDom Y.U σ (D.sp.W j) (Y.dict σ) (fun _ => (1 : ℂ)) := by
  obtain ⟨th, hr, hd, -⟩ := dictLoc_of_good Y h σ hσ
  obtain ⟨hP, hV⟩ := GlobalTheory.FinalJoin2.volPairEx_and_finVol D (D.sp.W j) (D.sp.W_sig j)
  exact aeDom_of_aut Y.d.Xo₂ Y.d.c₂ (adelAut_good Y h σ hσ) (quotSupp_of _ hV hP) (muUnit_one Y h σ hσ) hd
end GlobalTheory.PetDef
