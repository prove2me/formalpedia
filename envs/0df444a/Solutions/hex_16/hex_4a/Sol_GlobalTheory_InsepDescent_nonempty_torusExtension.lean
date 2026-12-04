-- Prove2me | solution 1 for GlobalTheory.InsepDescent.nonempty_torusExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:39.617758+00:00
-- url     : https://prove2.me/submissions/dc6a7321-d440-4d3d-b60e-b3749a389bc1

import Mathlib
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoveringAndSmoothnessIffOfSeparableSplitting
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Definitions.hex_6d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDvrTorusExtensionSpecialFibre
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_d6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianTorusAfterSeparable
import Theorems.hex_28.hex_ca.Thm_GlobalTheory_InsepDescent_exists_torus
import Theorems.hex_81.hex_85.Thm_GlobalTheory_InsepDescent_isLocalRing_tensor
import Theorems.hex_44.hex_46.Thm_GlobalTheory_InsepDescent_universallyInjective_spMap
import Theorems.hex_a6.hex_24.Thm_GlobalTheory_InsepDescent_exists_goodOpen
import Theorems.hex_c1.hex_3b.Thm_GlobalTheory_FieldBaseChange_flat_spMap
import Theorems.hex_1f.hex_7c.Thm_GlobalTheory_FieldBaseChange_surjective_spMap
import Theorems.hex_85.hex_e5.Thm_GlobalTheory_FlatQuotient_exists_desc
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LocTriv_main
import Theorems.hex_f0.hex_20.Thm_GlobalTheory_TorusQuotientGlue_main
import Theorems.hex_e8.hex_d2.Thm_GlobalTheory_UU_TQ_exists_desc
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_UU_eSec_comp_of_isGrpPullback
import Theorems.hex_8e.hex_eb.Thm_GlobalTheory_UU_isMonHom_of_over_isMonHom
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.SplitTorus
noncomputable section
open GlobalTheory GlobalTheory.InsepDescent
namespace GlobalTheory.InsepDescent
theorem _root_.solution {k K : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsPurelyInseparable k K] {G : Over (Sp k)} [GrpObj G] (hG : SmConn G) {G' : Over (Sp K)} [GrpObj G']
    {F : G'.left ⟶ G.left} (hF : IsGrpPullback G' G (spMap (algebraMap k K)) F) {X : Type} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (Q : TQ G' X) : Nonempty (TorusExtension G) := by
  have := FieldBaseChange.flat_spMap (algebraMap k K)
  have := FieldBaseChange.surjective_spMap (algebraMap k K)
  have := universallyInjective_spMap k K
  have : IsFinite (spMap (algebraMap k K)) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have : LocallyOfFinitePresentation (spMap (algebraMap k K)) := inferInstance
  have := isLocalRing_tensor k K
  have : IsNoetherianRing (K ⊗[k] K) := isNoetherian_of_tower K inferInstance
  obtain ⟨i, hm, hi⟩ := exists_torus
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k K K)) hF Q
  obtain ⟨B, _, q, ⟨-, hq, hf, hs, ha, hk, hc, hsm, hsep, hqc, hgc⟩, -⟩ :=
    TorusQuotientGlue.main k G hG X i hm (exists_goodOpen hF Q hi)
  have hB := isGrpPullback_pullback B (spMap (algebraMap k K))
  have w : (F ≫ q.left) ≫ B.hom = G'.hom ≫ spMap (algebraMap k K) := by rw [Category.assoc, Over.w, hF.1.w]
  let q' : G' ⟶ (Over.pullback (spMap (algebraMap k K))).obj B :=
    Over.homMk (hB.1.lift _ _ w) (hB.1.lift_snd _ _ w)
  have hq' : q'.left ≫ pullback.fst B.hom _ = F ≫ q.left := hB.1.lift_fst _ _ w
  have := isMonHom_of_over_isMonHom hF hB q q' hq'
  have := Q.q_hom
  have := Q.q_flat
  have := Q.q_surj
  have := Q.q_affine
  have := Q.isAb.proper
  obtain ⟨β, -, hβ⟩ := FlatQuotient.exists_desc Q.q Q.i q' Q.isKernel (by
    refine Over.OverMorphism.ext (hB.1.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hq', eSec_comp_of_isGrpPullback hB,
      ← Category.assoc, ← torusCompat_iff.1 hi, Category.assoc, ← Over.comp_left, hk.w, Over.comp_left,
      Rosenlicht.toUnit_left, Rosenlicht.toUnit_left, bcMap_hom_assoc])
  have : Surjective F := MorphismProperty.of_isPullback hF.1.flip ‹Surjective (spMap (algebraMap k K))›
  have e₁ : Q.q.left ≫ β.left ≫ pullback.fst B.hom _ = F ≫ q.left := by
    rw [← hq', ← hβ, Over.comp_left, Category.assoc]
  have : Surjective (Q.q.left ≫ β.left ≫ pullback.fst B.hom _) := by rw [e₁]; infer_instance
  have : Surjective (β.left ≫ pullback.fst B.hom _) := Surjective.of_comp Q.q.left _
  have e₂ : (β.left ≫ pullback.fst B.hom _) ≫ B.hom = Q.B.hom ≫ spMap (algebraMap k K) := by
    rw [Category.assoc, hB.1.w, Over.w_assoc]
  have : UniversallyClosed ((β.left ≫ pullback.fst B.hom _) ≫ B.hom) := by rw [e₂]; infer_instance
  have : UniversallyClosed B.hom := UniversallyClosed.of_comp_surjective (β.left ≫ pullback.fst B.hom _) _
  exact ⟨{ X := X, B := B, isAbelian := ⟨hc, hsm, {}, hgc⟩, q := q, q_hom := hq, q_flat := hf, q_surjective := hs,
           q_quasiCompact := inferInstance, i := i, i_hom := hm, isKernel := hk }⟩
end GlobalTheory.InsepDescent
