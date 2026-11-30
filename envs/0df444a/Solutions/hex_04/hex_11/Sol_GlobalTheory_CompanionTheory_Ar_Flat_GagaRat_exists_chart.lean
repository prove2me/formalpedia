-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:44:05.369616+00:00
-- url     : https://prove2.me/submissions/32477598-12f9-4064-aec6-c5422444223b

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplexStatement
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompareStatement
import Definitions.hex_f9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeBasisPullbackDominantStatement
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
theorem _root_.solution {K C : Type} [Field K] [CommRing C] [Algebra K C] (s : X ⟶ Sp K) (U : X.Opens)
    (hU : IsAffineOpen U) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (a : Sp A ⟶ X)
      (j : Sp (A ⊗[K] C) ⟶ pullback s (spMap (algebraMap K C))),
      IsOpenImmersion a ∧ Set.range a = (U : Set X) ∧ a ≫ s = spMap (algebraMap K A) ∧ IsOpenImmersion j ∧
      j ≫ pullback.fst s (spMap (algebraMap K C)) =
        spMap (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := A) (B := C)) ≫ a ∧
      j ≫ pullback.snd s (spMap (algebraMap K C)) =
        spMap (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := C)).toRingHom ∧
      Set.range j = pullback.fst s (spMap (algebraMap K C)) ⁻¹' (U : Set X) := by
  let ψ : CommRingCat.of K ⟶ Γ(X, U) := Spec.preimage (hU.fromSpec ≫ s)
  letI alg : Algebra K Γ(X, U) := ψ.hom.toAlgebra
  have hψ : hU.fromSpec ≫ s = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) := (Spec.map_preimage _).symm
  let y : Sp C ⟶ Sp K := spMap (algebraMap K C)
  let m : pullback (hU.fromSpec ≫ s) y ⟶ pullback s y :=
    pullback.lift (pullback.fst _ _ ≫ hU.fromSpec) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hpb : IsPullback (pullback.fst (hU.fromSpec ≫ s) y) m hU.fromSpec (pullback.fst s y) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  have hm : IsOpenImmersion m :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hpb
      (inferInstance : IsOpenImmersion hU.fromSpec)
  let e : pullback (hU.fromSpec ≫ s) y ≅ Spec (.of (Γ(X, U) ⊗[K] C)) :=
    pullback.congrHom hψ rfl ≪≫ pullbackSpecIso K Γ(X, U) C
  have hm1 : m ≫ pullback.fst s y = pullback.fst _ _ ≫ hU.fromSpec := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd s y = pullback.snd _ _ := pullback.lift_snd _ _ _
  have c1 : (pullback.congrHom hψ (rfl : y = y)).inv ≫ pullback.fst (hU.fromSpec ≫ s) y =
      pullback.fst _ y := by
    simp only [pullback.congrHom_inv, pullback.map]
    exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  have c2 : (pullback.congrHom hψ (rfl : y = y)).inv ≫ pullback.snd (hU.fromSpec ≫ s) y =
      pullback.snd _ y := by
    simp only [pullback.congrHom_inv, pullback.map]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have he1 : e.inv ≫ pullback.fst (hU.fromSpec ≫ s) y =
      spMap (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := Γ(X, U)) (B := C)) := by
    simp only [e, Iso.trans_inv, Category.assoc, c1]
    exact pullbackSpecIso_inv_fst K Γ(X, U) C
  have he2 : e.inv ≫ pullback.snd (hU.fromSpec ≫ s) y =
      spMap (Algebra.TensorProduct.includeRight (R := K) (A := Γ(X, U)) (B := C)).toRingHom := by
    simp only [e, Iso.trans_inv, Category.assoc, c2]
    exact pullbackSpecIso_inv_snd K Γ(X, U) C
  have hr : Set.range m = pullback.fst s y ⁻¹' (U : Set X) := by
    have e2 : m = hpb.isoPullback.hom ≫ pullback.snd hU.fromSpec (pullback.fst s y) :=
      (hpb.isoPullback_hom_snd).symm
    rw [e2, Scheme.Hom.comp_base, TopCat.coe_comp, hpb.isoPullback.hom.surjective.range_comp,
      Scheme.Pullback.range_snd, hU.range_fromSpec]
  refine ⟨Γ(X, U), inferInstance, alg, hU.fromSpec, e.inv ≫ m, inferInstance, hU.range_fromSpec, hψ,
    inferInstance, ?_, ?_, ?_⟩
  · show (e.inv ≫ m) ≫ pullback.fst s y = _
    rw [Category.assoc, hm1, ← Category.assoc, he1]
  · show (e.inv ≫ m) ≫ pullback.snd s y = _
    rw [Category.assoc, hm2, he2]
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, e.inv.surjective.range_comp]
    exact hr
end GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
