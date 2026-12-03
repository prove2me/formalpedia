-- Prove2me | solution 1 for GlobalTheory.exists_isMonHom_splitTorus_of_sq_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:08.889203+00:00
-- url     : https://prove2.me/submissions/7edb2b38-7828-4aa2-b615-d707331227f6

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_ab.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsUnitAddMonoidAlgebraIffOfTwoUniqueSums
import Definitions.hex_8b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsMonHomSplitTorusOfSqEqBot
import Theorems.hex_a5.hex_92.Thm_GlobalTheory_TorusDefect_exists_eq_univ
import Theorems.hex_78.hex_44.Thm_P2M_GlobalTheory_TorusDefect_exists_eq_univ__ffa80484f647
import Theorems.hex_78.hex_f2.Thm_GlobalTheory_TorusDefect_univ_add
import Theorems.hex_aa.hex_d1.Thm_GlobalTheory_TorusDefect_exists_affinization
import Theorems.hex_85.hex_56.Thm_GlobalTheory_TorusDefect_exists_inv_univ
import Theorems.hex_d3.hex_2d.Thm_GlobalTheory_TorusDefect_mul_comp_of_pullback
import Theorems.hex_32.hex_28.Thm_GlobalTheory_TorusDefect_exists_correction
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ad.hex_52.Thm_GlobalTheory_SqZero_comp_eq_one_of_mem_redKer
import Theorems.hex_7e.hex_a5.Thm_GlobalTheory_SqZero_mem_redKer
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_bf.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isMonHom_of_mul
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_left spMap_comp spMap_id)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (epsR IsLieBasis isMonHom_of_mul)
open scoped CategoryTheory.Obj
open AddMonoidAlgebra (single mapDomainAlgHom)
open GlobalTheory
open SqZero TorusDefect
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem _root_.solution (A : Type) [CommRing A] [IsLocalRing A]
    (J : Ideal A) (hJ : J ^ 2 = ⊥) (X : Type) [AddCommGroup X]
    (G : Over (Spec (CommRingCat.of A))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (f : splitTorus (Spec (CommRingCat.of A)) X ⟶ G)
    (hf : IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))).map f)) :
    ∃ f' : splitTorus (Spec (CommRingCat.of A)) X ⟶ G, IsMonHom f' ∧
      (Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))).map f' =
        (Over.pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))).map f := by
  have hL : ∃ (n : ℕ) (v : Fin n → (epsR A ⟶ G)), IsLieBasis v :=
    ReciprocityTheory.ChartRestriction.G.Chart.exists_isLieBasis G inferInstance
  obtain ⟨r, hr1, hr2⟩ := TorusDefect.exists_inv_univ (A := A) (X := X)
  obtain ⟨n, v, hv⟩ := hL
  have hur : ∀ {W : Over (Spec (CommRingCat.of A))} (q : sp (AddMonoidAlgebra A X) ⟶ W),
      univ A X ≫ r ≫ q = q := fun q => by rw [← Category.assoc, hr2, Category.id_comp]

  have hh : pull G (AddMonoidHom.inr X X) (univ A X ≫ f) /
      pull G (AddMonoidHom.inl X X + AddMonoidHom.inr X X) (univ A X ≫ f) *
      pull G (AddMonoidHom.inl X X) (univ A X ≫ f) ∈
      redKer G (J.map (algebraMap A (AddMonoidAlgebra A (X × X)))) := by
    rw [mem_redKer]
    have hx : ∀ u : X →+ X × X,
        spMap (Ideal.Quotient.mkₐ A (J.map (algebraMap A (AddMonoidAlgebra A (X × X))))) ≫
          pull G u (univ A X ≫ f) =
        (spMap ((Ideal.Quotient.mkₐ A (J.map (algebraMap A (AddMonoidAlgebra A (X × X))))).comp
          (mapDomainAlgHom A A u)) ≫ univ A X) ≫ f := fun u => by
      rw [pull, ptsMap_apply, ← Category.assoc, spMap_comp, Category.assoc]
    have hz : Spec.map (CommRingCat.ofHom (algebraMap A
        (AddMonoidAlgebra A (X × X) ⧸ J.map (algebraMap A (AddMonoidAlgebra A (X × X)))))) =
        Spec.map (CommRingCat.ofHom (Ideal.quotientMap
          (J.map (algebraMap A (AddMonoidAlgebra A (X × X)))) (algebraMap A _) Ideal.le_comap_map)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    rw [MonObj.comp_mul, GrpObj.comp_div, hx, hx, hx, univ_add,
      mul_comp_of_pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) f _ _ hz]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_one]
    abel
  obtain ⟨κ, hκ, hmul⟩ := TorusDefect.exists_correction hv hJ (univ A X ≫ f) hh
  have hpull : ∀ {C : Type} [CommRing C] [Algebra A C] (φ : AddMonoidAlgebra A (X × X) →ₐ[A] C)
      (u : X →+ X × X), spMap (φ.comp (mapDomainAlgHom A A u)) ≫ (univ A X ≫ f / κ) =
        spMap φ ≫ pull G u (univ A X ≫ f / κ) := fun φ u => by
    rw [pull, ptsMap_apply, ← Category.assoc, spMap_comp]
  refine ⟨r ≫ (univ A X ≫ f / κ), ?_, ?_⟩
  · refine isMonHom_of_mul _ fun T x y => ?_
    obtain ⟨C, _, _, p, hp, -⟩ := TorusDefect.exists_affinization (X := X) T
    obtain ⟨x', rfl⟩ := hp x
    obtain ⟨y', rfl⟩ := hp y
    obtain ⟨φ, rfl, rfl⟩ := TorusDefect.exists_eq_univ₂ x' y'
    rw [← MonObj.comp_mul, ← univ_add]
    simp only [Category.assoc, hur]
    rw [← MonObj.comp_mul, hpull, hpull, hpull, hmul]
    congr 1
    exact MonObj.comp_mul _ _ _
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.pullback_map_left, pullback.lift_fst]
      obtain ⟨a, ha⟩ : ∃ a : Over.mk (pullback.snd (splitTorus (Spec (CommRingCat.of A)) X).hom
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) ⟶ splitTorus (Spec (CommRingCat.of A)) X,
          a.left = pullback.fst _ _ := ⟨Over.homMk _ pullback.condition, rfl⟩
      obtain ⟨C, _, _, p, hp, hJC⟩ := TorusDefect.exists_affinization (X := X) (Over.mk
        (pullback.snd (splitTorus (Spec (CommRingCat.of A)) X).hom
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))))
      obtain ⟨a', ha'⟩ := hp a
      obtain ⟨ψ, hψ⟩ := TorusDefect.exists_eq_univ a'
      have hle : J.map (algebraMap A (AddMonoidAlgebra A X)) ≤ RingHom.ker (ψ : AddMonoidAlgebra A X →+* C) :=
        Ideal.map_le_iff_le_comap.2 fun j hj => by
          show ψ (algebraMap A _ j) = 0
          rw [AlgHom.commutes]
          exact hJC J _ rfl j hj
      have hκ0 : spMap ψ ≫ κ = 1 :=
        comp_eq_one_of_mem_redKer hκ ψ fun b hb => RingHom.mem_ker.1 (hle hb)
      have E : a ≫ r ≫ (univ A X ≫ f / κ) = a ≫ f := by
        rw [← ha', ← hψ]
        simp only [Category.assoc, hur]
        rw [GrpObj.comp_div, hκ0, div_one]
      rw [← ha, ← Over.comp_left, ← Over.comp_left, E]
    · simp only [Over.pullback_map_left, pullback.lift_snd]
end GlobalTheory
