-- Prove2me | solution 1 for GlobalTheory.DenseAff.chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:50:56.009351+00:00
-- url     : https://prove2.me/submissions/b7fc37ac-d3c7-4cfa-bf91-784f10d11871

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_47.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtChart
import Definitions.hex_40.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSectionsOfAlgebraicAffineNbhd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.DenseAff
namespace GlobalTheory.DenseAff
theorem _root_.solution (R : Type) [CommRing R] [IsLocalRing R] (U : Over (Sp R)) (hU : Smooth U.hom)
    (e : Sp R ⟶ U.left) (he : e ≫ U.hom = 𝟙 _) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (j : Spec (CommRingCat.of A) ⟶ U.left)
      (_ : IsOpenImmersion j) (_ : A →ₐ[R] R), Algebra.Smooth R A ∧
      j ≫ U.hom = Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hcV, -⟩ := U.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (e (closedPoint R))) isOpen_univ
  have hV : IsAffineOpen V := hV
  haveI : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have hrange : Set.range e ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨y, rfl⟩
    rw [hV.range_fromSpec]
    exact ((specializes_closedPoint y).map e.continuous).mem_open V.isOpen hcV
  have he' : IsOpenImmersion.lift hV.fromSpec e hrange ≫ hV.fromSpec = e := IsOpenImmersion.lift_fac _ _ _
  let φA : CommRingCat.of R ⟶ Γ(U.left, V) := Spec.preimage (hV.fromSpec ≫ U.hom)
  have hφA : Spec.map φA = hV.fromSpec ≫ U.hom := Spec.map_preimage _
  let εr : Γ(U.left, V) ⟶ CommRingCat.of R := Spec.preimage (IsOpenImmersion.lift hV.fromSpec e hrange)
  have hεr : Spec.map εr = IsOpenImmersion.lift hV.fromSpec e hrange := Spec.map_preimage _
  letI : Algebra R Γ(U.left, V) := φA.hom.toAlgebra
  haveI := hU
  have hsm : Smooth (hV.fromSpec ≫ U.hom) := inferInstance
  rw [← hφA, HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm
  have hcomp : φA ≫ εr = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hεr, hφA, ← Category.assoc, he', he, Spec.map_id]
  let ε : Γ(U.left, V) →ₐ[R] R :=
    { toRingHom := εr.hom
      commutes' := by
        intro r
        show εr.hom (φA.hom r) = r
        rw [← CommRingCat.comp_apply, hcomp]
        rfl }
  exact ⟨Γ(U.left, V), inferInstance, inferInstance, hV.fromSpec, inferInstance, ε,
    RingHom.smooth_algebraMap.mp hsm, hφA.symm⟩
end GlobalTheory.DenseAff
