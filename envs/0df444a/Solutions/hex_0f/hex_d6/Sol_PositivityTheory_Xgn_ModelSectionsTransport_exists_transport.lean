-- Prove2me | solution 1 for PositivityTheory.Xgn.ModelSectionsTransport.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:21:42.276367+00:00
-- url     : https://prove2.me/submissions/35f6be24-d1aa-44f4-9652-ca2d19c652da

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_3a.hex_93.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LevClauses
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_82.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObject
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_80.hex_8d.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ModuliNonemptyOfObj
import Definitions.hex_c1.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPrincipalDim
import Definitions.hex_c9.hex_e4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TateIsomorphismDescends
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_bf.hex_aa.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ModelObjectSections
import Theorems.hex_33.hex_5e.Thm_GlobalTheory_FullPoint_exists_tateIso_up
import Theorems.hex_78.hex_32.Thm_GlobalTheory_TorsionFieldExt_comp_injective
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_f7.hex_23.Thm_PositivityTheory_Xgn_ModelSectionsTransport_exists_common
import Theorems.hex_46.hex_c3.Thm_PositivityTheory_Xgn_tate_isomorphism_descends
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ModelSectionsTransport
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)
    {F K L : Type} [Field F] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [CharZero F]
    (t : SAB H (Sp F)) (ht : IsPrincipal t) (g : F →+* K) (h : F →+* L)
    (I : TateIso D L (Over.mk (spMap h) ⟶ t.G) (fun a g => g ≫ t.act.act a)
      (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c))) :
    ∃ J : TateIso D K (Over.mk (spMap g) ⟶ t.G) (fun a g => g ≫ t.act.act a)
      (fun n g g' c => Out.WeilIs t.G t.PP.L n g g' (unitOn c)),
      ∀ n, 0 < n → ∀ v (s : 𝟙_ (Over (Sp F)) ⟶ t.G), toUnit _ ≫ s = I.ev n v → toUnit _ ≫ s = J.ev n v := by
  obtain ⟨Ω, _, _, i, j, hij⟩ := exists_common g h
  haveI : CharZero K := charZero_of_injective_ringHom g.injective
  haveI : CharZero L := charZero_of_injective_ringHom h.injective
  let uK : Over.mk (spMap (i.comp g)) ⟶ Over.mk (spMap g) :=
    Over.homMk (spMap i) (spMap_comp g i).symm
  let uL : Over.mk (spMap (i.comp g)) ⟶ Over.mk (spMap h) :=
    Over.homMk (spMap j) (by rw [hij, spMap_comp]; rfl)
  obtain ⟨I', -, hI'⟩ := GlobalTheory.FullPoint.exists_tateIso_up (D := D)
    GlobalTheory.abelianSchemeLaws_all.1 (SabModel.pol t ht) t.act.act j uL rfl I
  obtain ⟨J, hJ⟩ := PositivityTheory.Xgn.tate_isomorphism_descends E H D (Sp F) (SabModel.pol t ht)
    t.act.act t.act.hom K Ω i _ _ uK rfl I'
  refine ⟨J, fun n hn v s hs => ?_⟩
  apply GlobalTheory.TorsionFieldExt.comp_injective uK t.G
  show uK ≫ (toUnit _ ≫ s) = uK ≫ J.ev n v
  rw [← hJ n v hn, hI' n v, ← hs, ← Category.assoc,
    toUnit_unique (uK ≫ toUnit _) (uL ≫ toUnit _), Category.assoc]
  rfl
