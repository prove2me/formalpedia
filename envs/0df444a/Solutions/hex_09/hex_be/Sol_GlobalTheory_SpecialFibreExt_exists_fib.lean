-- Prove2me | solution 1 for GlobalTheory.SpecialFibreExt.exists_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:32.31475+00:00
-- url     : https://prove2.me/submissions/a02f6f41-1557-414c-8d8c-48b074af5832

import Mathlib
import Definitions.hex_16.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_PsJetEqToJetOfNonempty
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_74.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionIsoIffAt
import Definitions.hex_b2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleOfGenericIso
import Definitions.hex_ad.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsExtBaseChange
import Theorems.hex_3a.hex_f6.Thm_GlobalTheory_SpecialFibreExt_exists_ext_baseChange
import Theorems.hex_33.hex_a1.Thm_GlobalTheory_SpecialFibreExt_comp_eqs
import Theorems.hex_8a.hex_e5.Thm_GlobalTheory_SpecialFibreExt_exists_level
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e6.hex_08.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CubicalPullbackLaw_CubicalPullLaw_ofHom
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_03.hex_44.Thm_GlobalTheory_PsiSpread_Extends_cube
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_4b.hex_33.Thm_GlobalTheory_TripleModel_isPullCubical_of_lbIso
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_50.hex_08.Thm_GlobalTheory_polBaseChange_holds
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.Pj Formalism.L2.FormalSeriesBounds
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpecialFibreExt
namespace GlobalTheory.SpecialFibreExt
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
    {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (e : ℕ) {k : Type} [Field k]
    (s : Sp k ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) :
    ∃ (φ : Fib k) (m : CubeMap φ.G G), IsGrpPullback φ.G G (s ≫ thick R I e) m.F ∧ m.e = s ≫ thick R I e ∧
      m.IsPullCubical φ.cub U.cubG := by
  obtain ⟨L, c, h₁, h₂⟩ := exists_level U e
  have gG := isGrpPullback_pullback (thickObj R I e G) s
  have gE := isGrpPullback_pullback G (thick R I e)
  have gB := isGrpPullback_pullback D.toPre.P.A (thick R I e)
  obtain ⟨hL, hr, ⟨c', h'⟩, -⟩ := Out.CubePf.cubePull _ _ _ _ (cubeMapOf gG) L c
  obtain ⟨P, g, hg, -, hmul, w, hw⟩ := GlobalTheory.polBaseChange_holds _ _ (s ≫ thick R I e) D.toPre.P
  have gP : IsGrpPullback P.A D.toPre.P.A (s ≫ thick R I e) g := ⟨hg, fun T x y x₀ y₀ hx hy => by
    obtain rfl : x₀ = toBase hg.w x := Over.OverMorphism.ext hx
    obtain rfl : y₀ = toBase hg.w y := Over.OverMorphism.ext hy
    rw [← hmul]; rfl⟩
  have wg : g ≫ D.toPre.P.A.hom = (P.A.hom ≫ s) ≫ thick R I e := hg.w.trans (Category.assoc _ _ _).symm
  have hp : gB.1.lift _ _ wg ≫ pullback.fst _ _ = g := gB.1.lift_fst _ _ wg
  have gP' : IsGrpPullback P.A (thickObj R I e D.toPre.P.A) s (gB.1.lift _ _ wg) :=
    gB.cancel (gP.congr rfl hp.symm) (gB.1.lift_snd _ _ wg)
  have := (U.gt e).q_hom
  have := (U.gt e).i_hom
  obtain ⟨q, i, hq, hi, sq, ker⟩ := exists_ext_baseChange gG gP' (U.gt e).q (U.gt e).i (U.gt e).isKernel
  obtain ⟨rig, hrig⟩ := P.rigid
  obtain ⟨cB⟩ := (GlobalTheory.firstFiveLaws.1.cube _ P ⟨P.L, rig, P.isLB, hrig⟩ rfl).1
  have hB := TripleModel.isPullCubical_of_lbIso GlobalTheory.globalFns_holds P.isAb gP cB D.toPre.cub
    (LBIso.symm ⟨w, hw⟩)
  have hF : (comp (cubeMapOf gG) (cubeAb (U.gt e))).F = (CubeMap.ofHom q).F ≫ (cubeMapOf gP).F := by
    show pullback.fst _ _ ≫ (U.gt e).q.left ≫ pullback.fst _ _ = q.left ≫ g
    rw [← Category.assoc, sq.w, Category.assoc, hp]
  have hs : Smooth ((Over.pullback s).obj (thickObj R I e G)).hom :=
    MorphismProperty.of_isPullback (P := @Smooth) (gG.comp gE).1 U.smooth
  refine ⟨{ G := (Over.pullback s).obj (thickObj R I e G), smooth := hs, L := _, cub := c', P := P, rig := rig
            rig_gen := hrig, cubB := cB, q := q
            q_flat := MorphismProperty.of_isPullback (P := @Flat) sq (U.gt e).q_flat
            q_surj := MorphismProperty.of_isPullback (P := @Surjective) sq (U.gt e).q_surj
            q_affine := isAffineHom_isStableUnderBaseChange.of_isPullback sq (U.gt e).q_affine
            X := D.toPre.X, i := i, i_hom := hi, isKernel := ker
            pull := pullCubCancel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF (comp_eqs _ _ _ hF).1 (comp_eqs _ _ _ hF).2 hB
              (pullCubComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl h₂ h') },
    comp (cubeMapOf gG) (cubeFst I G e), gG.comp gE, rfl,
    pullCubComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl h₁ h'⟩
end GlobalTheory.SpecialFibreExt
