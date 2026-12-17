-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.mem_spanOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:43.609483+00:00
-- url     : https://prove2.me/submissions/2dbde364-33c5-40ae-a661-8fa52c07f294

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_7f.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelHodgeRelayStatement
import Definitions.hex_51.hex_59.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PtAfTypeMain
import Definitions.hex_5d.hex_c8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestOrderSections
import Definitions.hex_e6.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelMem
import Definitions.hex_f5.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ReducesAtOfWithE
import Definitions.hex_d9.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsDualFamily
import Definitions.hex_f9.hex_2f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_Typed
import Definitions.hex_2b.hex_bb.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsUnitOfVal
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
import Definitions.hex_1b.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestGroupPointExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o C] [Algebra Ω C] (RC : Subalgebra o C)
    {r : ℕ} (L : AddSubgroup (Fin r → Ω)) {a : Fin r → Ω} (ha : a ∈ L) :
    (fun k => algebraMap Ω C (a k)) ∈ spanOver RC (bcMap Ω C _ '' L) :=
  AddSubgroup.subset_closure ⟨1, RC.one_mem, _, ⟨a, ha, rfl⟩, (one_smul _ _).symm⟩
end PositivityTheory.Xgn.TestGroupPoint
