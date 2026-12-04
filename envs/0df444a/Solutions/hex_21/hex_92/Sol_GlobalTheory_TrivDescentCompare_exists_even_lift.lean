-- Prove2me | solution 1 for GlobalTheory.TrivDescentCompare.exists_even_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:06:25.988511+00:00
-- url     : https://prove2.me/submissions/8a7a7547-46cf-40d9-a540-4a88c27b3ebe

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_ConnectedSpaceTorus
import Definitions.hex_5b.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_WeightBundle
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_NotExistsEvenTwistSymOne
import Definitions.hex_98.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothProjOfFree
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_09.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvSurjective
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_9f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitOfIsWtZero
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Theorems.hex_a5.hex_dd.Thm_GlobalTheory_TrivDescentCompare_exists_cubTriv_restrict
import Theorems.hex_98.hex_df.Thm_GlobalTheory_TrivDescentCompare_comp_of_eq
import Theorems.hex_d0.hex_c5.Thm_GlobalTheory_TrivDescentCompare_biTriv_of_cubTriv
import Theorems.hex_c5.hex_79.Thm_GlobalTheory_TrivDescentCompare_exists_cubTriv_push
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_bd.hex_de.Thm_GlobalTheory_SplitTorus_isGrpPullback_bcMap
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_48.hex_5f.Thm_GlobalTheory_UU_isCPMap_comp_cancel
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalBundleRestrictions
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TrivDescentCompare
namespace GlobalTheory.TrivDescentCompare
theorem _root_.solution {A : Type} [CommRing A] {J : Ideal A} (hb : BiLiftAlong J) (hc : CubLiftAlong J)
    {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {G : Over (Spec (CommRingCat.of A))}
    [GrpObj G] [IsCommMonObj G] {G' : Over (Spec (CommRingCat.of (A ⧸ J)))} [GrpObj G'] [IsCommMonObj G']
    {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ red J} {P : CP G} {P' : CP G'} {w}
    (hP : IsCPMap P' P (red J) F hw w) {i : splitTorus _ X ⟶ G} {i' : splitTorus _ X ⟶ G'} [IsMonHom i] [IsMonHom i']
    (hi : TorusCompat (red J) F i' i) (h : ∃ σ' : CubTriv P'.c i', σ'.Even) : ∃ σ : CubTriv P.c i, σ.Even := by
  obtain ⟨σ', e'⟩ := h
  obtain ⟨P₀, w₀, h₀⟩ := exists_pull P (toBase_mul_of_isMonHom i (by simp))
  obtain ⟨P₁, w₁, h₁⟩ := exists_pull P' (toBase_mul_of_isMonHom i' (by simp))
  have hh : (SplitTorus.bcMap (red J) X ≫ i.left) ≫ G.hom = (splitTorus _ X).hom ≫ red J ≫ 𝟙 _ := by
    rw [Category.assoc, Over.w, SplitTorus.bcMap_hom, Category.comp_id]
  obtain ⟨w₂, h₂, -⟩ := comp_of_eq hh ((Category.id_comp _).trans (Category.comp_id _).symm)
    (torusCompat_iff.1 hi).symm hP h₁
  obtain ⟨w₃, h₃, -⟩ := (isCPMap_comp_cancel _ _ _ (𝟙 _) (red J) G _ _ P P₀ P₁ _ _ w₀ _
    (SplitTorus.bcMap_hom (red J) X) hh h₀).2 (BiextCheck.toBase_mul_bcMap _) w₂ h₂
  obtain ⟨σ₁, e₁, -⟩ := exists_cubTriv_restrict (i' := 𝟙 _) (E := 𝟙 _) h₁ (by simp)
    (toBase_mul_of_isMonHom (𝟙 _) _) rfl σ'
  have gp := SplitTorus.isGrpPullback_bcMap (red J) X
  obtain ⟨σ₀, e₀⟩ := hc X _ (TQ.torus _ X) _ _ _ gp P₀ P₁ w₃ h₃ (𝟙 _) inferInstance (torusCompat_bcMap _)
    (hb X _ (TQ.torus _ X) _ _ _ gp P₀ P₁ w₃ h₃ (𝟙 _) inferInstance (torusCompat_bcMap _) (biTriv_of_cubTriv σ₁))
    ⟨σ₁, e₁ e'⟩
  exact exists_cubTriv_push h₀ σ₀ e₀
end GlobalTheory.TrivDescentCompare
