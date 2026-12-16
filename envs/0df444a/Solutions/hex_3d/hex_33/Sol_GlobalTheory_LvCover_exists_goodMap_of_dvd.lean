-- Prove2me | solution 1 for GlobalTheory.LvCover.exists_goodMap_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:00:20.903702+00:00
-- url     : https://prove2.me/submissions/f1dc0ac9-af08-489d-99b9-4d83ee314403

import Mathlib
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_78.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapLevelDivides
import Theorems.hex_86.hex_98.Thm_GlobalTheory_LvCover_fieldMap_surjective
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e2.hex_ca.Thm_GlobalTheory_moduliScheme_levelMaps_heckePoints
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LvCover
namespace GlobalTheory.LvCover
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), 1 ≤ D.p + D.q →
    ∀ (l l' : Level H), l'.Dvd l → ∀ (Xo : Moduli D l) (Xo' : Moduli D l') (c : Coeff l) (c' : Coeff l') (h : c'.F ≤ c.F)
      (Y : GlobalTheory.TorRef.GMod Xo c) (Y' : GlobalTheory.TorRef.GMod Xo' c'), ∃ r, GlobalTheory.LvCover.GoodMap h Y Y' r := by
  intro E _ _ _ H D hpq l l' hd Xo Xo' c c' h Y Y'
  obtain ⟨-, hN⟩ := GlobalTheory.moduliScheme_levelMaps_heckePoints
  obtain ⟨r₀, -, m, -, -, -, -, -, hF⟩ := (hN E H D hpq).1 l' l Xo' Xo hd
  obtain ⟨rF, h₁, h₂, -, -, hsF, -⟩ := hF (GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm.lowerCoeff hd c) c rfl
  let c'' := GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm.lowerCoeff hd c
  have h' : c'.F ≤ c''.F := h
  refine ⟨rF ≫ fieldMap Xo' h', ⟨?_, ?_, ?_⟩⟩
  · have hfst : (rF ≫ fieldMap Xo' h') ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r₀ := by
      rw [Category.assoc, show fieldMap Xo' h' ≫ pullback.fst _ _ = pullback.fst _ _ from pullback.lift_fst _ _ _, h₁]
    obtain ⟨n, -⟩ := GlobalTheory.LevelCover.sab_comp Y.m0.toSABMap m rfl
    obtain ⟨n', -⟩ := GlobalTheory.LevelCover.sab_cancel Y'.m0.toSABMap n _ hfst
    exact ⟨(GlobalTheory.ShFam.TwMap.reflEquiv _ _ _).symm n'⟩
  · haveI := fieldMap_surjective Xo' h'
    exact (rF ≫ fieldMap Xo' h').surjective
  · rw [Category.assoc, show fieldMap Xo' h' ≫ pullback.snd _ _ = pullback.snd _ _ ≫ _ from pullback.lift_snd _ _ _,
      ← Category.assoc, h₂, Category.assoc, GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm.spMap_inclusion_comp]
end GlobalTheory.LvCover
