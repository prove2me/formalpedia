-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_zero_unit_core
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T06:58:54.63335+00:00
-- url     : https://prove2.me/submissions/ad93acb2-b39c-49f2-83cb-8487ab3a321c

import Mathlib
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_b9.hex_f5.Thm_WeilConjectures_Etale_finiteFlatTrace_const_comp_clopen
import Theorems.hex_6f.hex_72.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_clopen_degreeZero_proper
import Theorems.hex_38.hex_d5.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_zero_unit
import Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
import Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_82.hex_ec.Def_WeilConjectures_Etale_RfShriekAbsoluteHeavy
import Definitions.hex_5c.hex_50.Def_WeilConjectures_Etale_RfShriekProjHeavy
import Definitions.hex_b9.hex_c0.Def_WeilConjectures_Etale_RfShriekStalkHeavy
import Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
import Definitions.hex_c3.hex_f6.Def_WeilConjectures_Etale_StalkBaseChangeThmHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_e9.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveAlgHeavy
import Definitions.hex_53.hex_15.Def_WeilConjectures_HigherDirectImage_CurveClosedHeavy4
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Definitions.hex_ff.hex_53.Def_WeilConjectures_HigherDirectImage_CurveExtSecHeavy
import Definitions.hex_ad.hex_1d.Def_WeilConjectures_HigherDirectImage_CurveGenusHeavy
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Definitions.hex_ef.hex_21.Def_WeilConjectures_HigherDirectImage_CurveRadIntHeavy
import Definitions.hex_a6.hex_1f.Def_WeilConjectures_HigherDirectImage_SpLiftHeavy
import Definitions.hex_d0.hex_6f.Def_WeilConjectures_HigherDirectImage_SpStalkHeavy2
import Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
import Definitions.hex_19.hex_c2.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineConstFieldChangeHeavy
import Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
import Definitions.hex_04.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeRightDerivedHeavy
import Definitions.hex_c1.hex_34.Def_WeilConjectures_TraceFormula_CorollaryPNHcConstrHeavy
import Definitions.hex_8f.hex_f6.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy1
import Definitions.hex_2b.hex_47.Def_WeilConjectures_TraceFormula_CorollaryPNHcGeomHeavy2
import Definitions.hex_44.hex_c7.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyperHeavy
import Definitions.hex_17.hex_5d.Def_WeilConjectures_TraceFormula_CorollaryPNHcReduceHeavy2
import Definitions.hex_89.hex_44.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy3
import Definitions.hex_f4.hex_d1.Def_WeilConjectures_TraceFormula_FinitenessCdCurveColimHeavy
import Definitions.hex_a6.hex_55.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy1
import Definitions.hex_19.hex_91.Def_WeilConjectures_TraceFormula_FinitenessCdCurveLerayHeavy4
import Definitions.hex_81.hex_cf.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsionHeavy
import Definitions.hex_d8.hex_f0.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy3
import Definitions.hex_de.hex_24.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy1
import Definitions.hex_6a.hex_64.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy1
import Definitions.hex_3a.hex_1d.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy2
import Definitions.hex_0f.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeffHeavy
import Definitions.hex_fc.hex_e4.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidHeavy2
import Definitions.hex_39.hex_99.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy1
import Definitions.hex_0e.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy2
import Definitions.hex_ac.hex_94.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy4
import Definitions.hex_38.hex_cb.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy1
import Definitions.hex_2d.hex_31.Def_WeilConjectures_TraceFormula_FinitenessFiniteGenericHeavy2
import Definitions.hex_d2.hex_c2.Def_WeilConjectures_TraceFormula_FinitenessFiniteIsoHeavy1
import Definitions.hex_d7.hex_d7.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy2
import Definitions.hex_1e.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy1
import Definitions.hex_e1.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy2
import Definitions.hex_cb.hex_77.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedResHeavy
import Definitions.hex_cb.hex_fc.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy2
import Definitions.hex_74.hex_05.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy3
import Definitions.hex_f0.hex_39.Def_WeilConjectures_TraceFormula_FinitenessNoethGenericHeavy4
import Definitions.hex_b7.hex_06.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataRingHeavy
import Definitions.hex_3c.hex_f3.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy1
import Definitions.hex_6e.hex_fa.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy3
import Definitions.hex_2c.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy4
import Definitions.hex_f4.hex_fb.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy5
import Definitions.hex_2b.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessRadGenChartHeavy
import Definitions.hex_18.hex_43.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy1
import Definitions.hex_a0.hex_8b.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy2
import Definitions.hex_8e.hex_f9.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy3
import Definitions.hex_c0.hex_46.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy1
import Definitions.hex_9f.hex_40.Def_WeilConjectures_TraceFormula_FinitenessRadPushMainHeavy3
import Definitions.hex_96.hex_65.Def_WeilConjectures_TraceFormula_FinitenessRadicialBCHeavy
import Definitions.hex_79.hex_d4.Def_WeilConjectures_TraceFormula_FinitenessRadicialFrobHeavy2
import Definitions.hex_42.hex_a9.Def_WeilConjectures_TraceFormula_FinitenessSteinGenAssemblyHeavy
import Definitions.hex_71.hex_c4.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrinkHeavy
import Definitions.hex_c7.hex_6f.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy1
import Definitions.hex_e2.hex_01.Def_WeilConjectures_TraceFormula_GlueFibrationRfHeavy2
import Definitions.hex_c6.hex_5f.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy1
import Definitions.hex_6d.hex_46.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanishHeavy2
import Definitions.hex_65.hex_ba.Def_WeilConjectures_TraceFormula_ProjBCHomologyHeavy
import Definitions.hex_fe.hex_9d.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy1
import Definitions.hex_a8.hex_3b.Def_WeilConjectures_TraceFormula_ProjBCQuasiIsoHeavy3
import Definitions.hex_63.hex_ea.Def_WeilConjectures_TraceFormula_ProjDevissageGEHeavy
import Definitions.hex_02.hex_ac.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy4
import Definitions.hex_70.hex_f5.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy6
import Definitions.hex_50.hex_c6.Def_WeilConjectures_TraceFormula_ProjP1BaseChangeHeavy
import Definitions.hex_ff.hex_c3.Def_WeilConjectures_TraceFormula_ProjP1PointsHeavy
import Definitions.hex_3d.hex_d9.Def_WeilConjectures_TraceFormula_ProjPNGoodHeavy3
import Definitions.hex_11.hex_8b.Def_WeilConjectures_TraceFormula_ProjResGlueHeavy
import Definitions.hex_01.hex_7e.Def_WeilConjectures_TraceFormula_ProjTorsionRqHeavy
import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Definitions.hex_d9.hex_c1.Def_WeilConjectures_PoincareDuality_TraceFKQfTracePointModelHeavy
import Theorems.hex_f6.hex_17.Thm_WeilConjectures_Etale_qfTraceConst_zeroChart_clopen_finiteFlat

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_zero_unit_core`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

set_option Elab.async false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "PF" => smallEtalePushforward
local notation "PC" => smallEtalePushforwardComp
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem zn_shape {D ℰ 𝒜 ℬ 𝒞 : Type*} [Category* D] [Category* ℰ] [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] (L : D ⥤ ℰ) (K₀ : ℰ ⥤ 𝒜) (Ra : 𝒜 ⥤ ℬ) (K₁ : ℰ ⥤ ℬ) (RC : ℬ ⥤ 𝒞) (Rc : 𝒜 ⥤ 𝒞)
    {H : D ⥤ 𝒞} (E : (L ⋙ K₀) ⋙ Rc ≅ (L ⋙ K₀) ⋙ Ra ⋙ RC) (q : K₀ ⋙ Ra ⟶ K₁) (T : (L ⋙ K₁) ⋙ RC ⟶ H)
    (x : D) :
    (E.hom ≫ (Functor.associator (L ⋙ K₀) Ra RC).inv ≫
        Functor.whiskerRight ((Functor.associator L K₀ Ra).hom ≫ Functor.whiskerLeft L q) RC ≫ T).app x =
      E.hom.app x ≫ RC.map (q.app (L.obj x)) ≫ T.app x := by
  simp

private theorem zn_unit_trace {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g] (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullbackPushforwardAdjunction g).unit.app F ≫ (finiteFlatTrace g).hom.app F = 𝟙 F := by
  have h := (finiteFlatTrace g).rank 1 (fun y => congrFun (Scheme.Hom.finrank_eq_one_of_isIso g) y) F
  rw [h, one_smul]

private def zn_pushEquiv {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g] :
    SmallEtaleAbelianSheaf X ≌ SmallEtaleAbelianSheaf Y :=
  CategoryTheory.Equivalence.mk (PF g) (PF (inv g))
    ((smallEtalePushforwardId X).symm ≪≫ eqToIso (congrArg PF (IsIso.hom_inv_id g)).symm ≪≫ (PC g (inv g)).symm)
    (PC (inv g) g ≪≫ eqToIso (congrArg PF (IsIso.inv_hom_id g)) ≪≫ smallEtalePushforwardId Y)

private theorem zn_unit_isIso {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g] (F : SmallEtaleAbelianSheaf Y) :
    IsIso ((smallEtalePullbackPushforwardAdjunction g).unit.app F) := by
  haveI : (PF g).IsEquivalence := (zn_pushEquiv g).isEquivalence_functor
  exact (smallEtalePullbackPushforwardAdjunction g).isIso_unit_app_iff_mem_essImage.2
    (Functor.EssSurj.mem_essImage _ F)

private theorem zn_trace_unit {X Y : Scheme.{0}} (g : X ⟶ Y) [IsIso g] (F : SmallEtaleAbelianSheaf Y) :
    (finiteFlatTrace g).hom.app F ≫ (smallEtalePullbackPushforwardAdjunction g).unit.app F = 𝟙 _ := by
  haveI := zn_unit_isIso g F
  rw [IsIso.eq_inv_of_hom_inv_id (zn_unit_trace g F), IsIso.inv_hom_id]

private theorem zn_rho_nat {Y Q S : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] [IsClosedImmersion k] (q : Q ⟶ S)
    {F F' : SmallEtaleAbelianSheaf Y} (g : F ⟶ F') :
    (RfShriek.higher k q (2 * 0)).map g ≫ (higherDirectImageZeroIso q).hom.app ((shriek k).obj F') ≫
        (PF q).map ((ShriekFin.clopenIso k).hom.app F') ≫ (PC k q).hom.app F' =
      ((higherDirectImageZeroIso q).hom.app ((shriek k).obj F) ≫ (PF q).map ((ShriekFin.clopenIso k).hom.app F) ≫
        (PC k q).hom.app F : (RfShriek.higher k q (2 * 0)).obj F ⟶ _) ≫ (PF (k ≫ q)).map g := by
  have n1 := (higherDirectImageZeroIso q).hom.naturality ((shriek k).map g)
  have n2 := (ShriekFin.clopenIso k).hom.naturality g
  have n3 := (PC k q).hom.naturality g
  simp only [Functor.comp_map] at n3
  erw [reassoc_of% n1]
  rw [← (PF q).map_comp_assoc, n2, (PF q).map_comp_assoc, n3]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

private theorem zn_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A)))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdC : ∀ s : Spec (.of A), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d)
    (hda : ∀ y : Spec (.of (MvPolynomial (Fin d) A)), topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (ν : ℕ) :
    (relativeChartAt ℓ hℓ A d u a ha C hC hf c hc).app ν =
      (@lerayNativeLevelsNatIso K _ _ X _ _ _ _ _ (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j _ c.p _ C.j _ C.p _
          a.j _ a.p (IsProper.instOfIsFinite a.p) _ _ _ _ _ hc hC ha hfac d 0 ℓ _ hdC hda hY hS).hom.app ν ≫
        (RfShriek.higher C.j C.p (2 * d)).map ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) ≫
        (relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν := by
  have h1 : relativeChartAt ℓ hℓ A d u a ha C hC hf c hc =
      ((@lerayNativeLevelsNatIso K _ _ X _ _ _ _ _ (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j _ c.p _ C.j _ C.p _
          a.j _ a.p (IsProper.instOfIsFinite a.p) _ _ _ _ _ hc hC ha hfac d 0 ℓ _ hdC hda hY hS :
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * d) ≅
            CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ RfShriek.higher C.j C.p (2 * d)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)) (RfShriek.higher C.j C.p (2 * d)) ≫
        (relativeAffineSpaceTop ℓ hℓ A d C hC).hom) := rfl
  rw [h1]
  exact zn_shape _ _ _ _ _ _ _ _ _ ν

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem zn_sig1 (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (MvPolynomial (Fin 0) A))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))))) (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [IsClosedImmersion c.j] [IsClosedImmersion C.j] [IsClosedImmersion a.j]
    [IsIso (a.j ≫ a.p)] [IsIso (C.j ≫ C.p)] [IsIso (c.j ≫ c.p)]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin 0) A)))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdC : ∀ s : Spec (.of A), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hda : ∀ y : Spec (.of (MvPolynomial (Fin 0) A)), topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin 0) A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hrk : LocallyProjective K (a.p ≫ C.j)) (hp₀ : LocallyProjective K ((a.p ≫ C.j) ≫ C.p)) (ν : ℕ)
    {𝒮 : Type*} [Category* 𝒮] (G : SmallEtaleAbelianSheaf (Spec (.of (MvPolynomial (Fin 0) A))) ⥤ 𝒮) :
    @Eq (((CurveTr.Dsh ℓ X ⋙ RfShriek.higher a.j a.p (2 * 0) ⋙ G).obj ν) ⟶ G.obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν))
      (G.map ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν)))
      (CategoryStruct.comp (X := (CurveTr.Dsh ℓ X ⋙ RfShriek.higher a.j a.p (2 * 0) ⋙ G).obj ν)
        (Y := G.obj ((smallEtalePushforward (a.j ≫ a.p)).obj ((CurveTr.Dsh ℓ X).obj ν))) (Z := G.obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν))
        (G.map ((openFiniteModelHigherZeroIso a.j a.p).hom.app ((CurveTr.Dsh ℓ X).obj ν)))
        (G.map (X := ((smallEtalePushforward (a.j ≫ a.p)).obj ((CurveTr.Dsh ℓ X).obj ν))) (Y := ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν)) ((smallEtalePushforward (a.j ≫ a.p)).map (constIso (a.j ≫ a.p) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (finiteFlatTrace (a.j ≫ a.p)).hom.app (const _ ((CurveTr.Lseq ℓ).obj ν))))) := by
  have hk := ((congrArg (fun t => G.map t) (WeilConjectures.Etale.qfTraceConst_zeroChart_clopen_finiteFlat ℓ hℓ A u a ha C hC hf c hc hfac hdC hda hY hS hrk hp₀ ν)).trans (G.map_comp _ _))
  exact hk

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem zn_tu (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (MvPolynomial (Fin 0) A))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))))) (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [IsClosedImmersion c.j] [IsClosedImmersion C.j] [IsClosedImmersion a.j]
    [IsIso (a.j ≫ a.p)] [IsIso (C.j ≫ C.p)] [IsIso (c.j ≫ c.p)]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin 0) A)))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdC : ∀ s : Spec (.of A), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hda : ∀ y : Spec (.of (MvPolynomial (Fin 0) A)), topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin 0) A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hrk : LocallyProjective K (a.p ≫ C.j)) (hp₀ : LocallyProjective K ((a.p ≫ C.j) ≫ C.p)) (ν : ℕ) :
    (relativeAffineSpaceTop ℓ hℓ A 0 C hC).hom.app ν ≫
      (smallEtalePullbackPushforwardAdjunction (C.j ≫ C.p)).unit.app ((CurveTr.Dsh ℓ (Spec (.of A))).obj ν) ≫
      (smallEtalePushforward (C.j ≫ C.p)).map (constIso (C.j ≫ C.p) ((CurveTr.Lseq ℓ).obj ν)).hom =
    (higherDirectImageZeroIso C.p).hom.app ((shriek C.j).obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν)) ≫
      (smallEtalePushforward C.p).map ((ShriekFin.clopenIso C.j).hom.app ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν)) ≫
      (smallEtalePushforwardComp C.j C.p).hom.app ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν) := by
  have hk := (relativeAffineSpaceTop_zero_unit ℓ hℓ A C hC
    (by rw [Category.assoc, C.fac, relativePolynomialZeroIso_over]) ν)
  exact hk

private theorem zn_asm2 {𝒮 : Type*} [Category* 𝒮] {S₀ S₁ M₁ M₂ M₃ S₂ S₃ S₄ S₅ : 𝒮}
    {ch : S₀ ⟶ S₁} {E : S₀ ⟶ M₁} {Gσ : M₁ ⟶ M₂} {T : M₂ ⟶ S₁} {Go : M₁ ⟶ M₃} {Gx : M₃ ⟶ M₂}
    {ρ₁ : M₃ ⟶ S₂} {ρ₂ : M₂ ⟶ S₃} {πx : S₂ ⟶ S₃} {ρc : S₀ ⟶ S₄} {e : S₄ ⟶ S₅} {pci : S₅ ⟶ S₂}
    {Yπ : S₁ ⟶ S₃} {Xπ : S₃ ⟶ S₁} {Xf : S₄ ⟶ S₁} {Yf : S₁ ⟶ S₄}
    (hr : ch = E ≫ Gσ ≫ T) (hs : Gσ = Go ≫ Gx) (hc : E ≫ Go ≫ ρ₁ = ρc ≫ e ≫ pci)
    (hn : Gx ≫ ρ₂ = ρ₁ ≫ πx) (ht : T ≫ Yπ = ρ₂) (hyx : Yπ ≫ Xπ = 𝟙 S₁)
    (hf : e ≫ pci ≫ πx ≫ Xπ = Xf) (hxy : Xf ≫ Yf = 𝟙 S₄) :
    ch ≫ Yf = ρc := by
  have hT : T = ρ₂ ≫ Xπ := by rw [← ht, Category.assoc, hyx, Category.comp_id]
  subst hr hs hT
  simp only [Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hc, reassoc_of% hf, hxy, Category.comp_id]

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency.types false in

/-- The dimension-zero chart trace at an isomorphism is inverse to the unit (core) -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (MvPolynomial (Fin 0) A))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))))) (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [IsClosedImmersion c.j] [IsClosedImmersion C.j] [IsClosedImmersion a.j]
    [IsIso (a.j ≫ a.p)] [IsIso (C.j ≫ C.p)] [IsIso (c.j ≫ c.p)]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin 0) A)))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdC : ∀ s : Spec (.of A), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hda : ∀ y : Spec (.of (MvPolynomial (Fin 0) A)), topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin 0) A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hrk : LocallyProjective K (a.p ≫ C.j)) (hp₀ : LocallyProjective K ((a.p ≫ C.j) ≫ C.p)) (ν : ℕ) :
    (relativeChartAt ℓ hℓ A 0 u a ha C hC hf c hc).app ν ≫
      (smallEtalePullbackPushforwardAdjunction (c.j ≫ c.p)).unit.app ((CurveTr.Dsh ℓ (Spec (.of A))).obj ν) ≫
      (smallEtalePushforward (c.j ≫ c.p)).map (constIso (c.j ≫ c.p) ((CurveTr.Lseq ℓ).obj ν)).hom =
    (((higherDirectImageZeroIso c.p).hom.app ((shriek c.j).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforward c.p).map ((ShriekFin.clopenIso c.j).hom.app ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (smallEtalePushforwardComp c.j c.p).hom.app ((CurveTr.Dsh ℓ X).obj ν) :
        (higher c (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _)) := by
  have : ∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ a.j a.p x
  have hYX : ((smallEtalePullbackPushforwardAdjunction (C.j ≫ C.p)).unit.app ((CurveTr.Dsh ℓ (Spec (.of A))).obj ν) ≫
      (smallEtalePushforward (C.j ≫ C.p)).map (constIso (C.j ≫ C.p) ((CurveTr.Lseq ℓ).obj ν)).hom) ≫
      ((smallEtalePushforward (C.j ≫ C.p)).map (constIso (C.j ≫ C.p) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
      (finiteFlatTrace (C.j ≫ C.p)).hom.app (const _ ((CurveTr.Lseq ℓ).obj ν))) = 𝟙 _ := by
    rw [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact zn_unit_trace (C.j ≫ C.p) _
  have hXY : ((smallEtalePushforward (c.j ≫ c.p)).map (constIso (c.j ≫ c.p) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
      (finiteFlatTrace (c.j ≫ c.p)).hom.app (const _ ((CurveTr.Lseq ℓ).obj ν))) ≫
      ((smallEtalePullbackPushforwardAdjunction (c.j ≫ c.p)).unit.app ((CurveTr.Dsh ℓ (Spec (.of A))).obj ν) ≫
      (smallEtalePushforward (c.j ≫ c.p)).map (constIso (c.j ≫ c.p) ((CurveTr.Lseq ℓ).obj ν)).hom) = 𝟙 _ := by
    have h := zn_trace_unit (c.j ≫ c.p) ((CurveTr.Dsh ℓ (Spec (.of A))).obj ν)
    rw [Category.assoc]
    erw [reassoc_of% h]
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hk := (zn_asm2
    (S₀ := (CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * (0 + 0))).obj ν)
    (M₂ := (RfShriek.higher C.j C.p (2 * 0)).obj ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν))
    (zn_read ℓ hℓ A 0 u a ha C hC hf c hc hfac hdC hda hY hS ν)
    (zn_sig1 ℓ hℓ A u a ha C hC hf c hc hfac hdC hda hY hS hrk hp₀ ν (RfShriek.higher C.j C.p (2 * 0)))
    (lerayNativeLevelsNatIso_clopen_degreeZero_proper (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p C.j C.p a.j a.p hc hC ha hrk hp₀
      hfac ℓ hdC hda hY hS ν)
    (zn_rho_nat C.j C.p (F := ((smallEtalePushforward (a.j ≫ a.p)).obj ((CurveTr.Dsh ℓ X).obj ν))) (F' := ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin 0) A)))).obj ν)) ((smallEtalePushforward (a.j ≫ a.p)).map (constIso (a.j ≫ a.p) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
        (finiteFlatTrace (a.j ≫ a.p)).hom.app (const _ ((CurveTr.Lseq ℓ).obj ν))))
    (zn_tu ℓ hℓ A u a ha C hC hf c hc hfac hdC hda hY hS hrk hp₀ ν)
    hYX
    (finiteFlatTrace_const_comp_clopen ℓ c.j c.p C.j C.p a.j a.p hfac ν)
    hXY)
  exact hk

end WeilConjectures.Etale
end

end
