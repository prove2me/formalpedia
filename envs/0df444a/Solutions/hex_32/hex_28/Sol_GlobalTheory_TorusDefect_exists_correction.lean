-- Prove2me | solution 1 for GlobalTheory.TorusDefect.exists_correction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:58:15.957356+00:00
-- url     : https://prove2.me/submissions/cb7b2e5c-990e-4f0e-9131-8bf919ae4c45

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
import Theorems.hex_da.hex_8e.Thm_GlobalTheory_TorusDefect_pull_pull
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_TorusDefect_coe_pullKer
import Theorems.hex_3a.hex_a5.Thm_GlobalTheory_TorusDefect_exists_coboundary
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_d3.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_left
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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
open GlobalTheory GlobalTheory.TorusDefect
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.SqZero GlobalTheory.Diag
variable {A : Type} [CommRing A] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {C C' : Type} [CommRing C] [Algebra A C] [CommRing C'] [Algebra A C']
variable {G : Over (Spec (CommRingCat.of A))} [GrpObj G] {J : Ideal A}
  {Z : Type} [AddCommGroup Z]
variable [IsCommMonObj G] [Smooth G.hom] {n : ℕ} {v : Fin n → (epsR A ⟶ G)}
open AddMonoidHom
namespace GlobalTheory.TorusDefect
theorem _root_.solution (hv : IsLieBasis v) (hJ : J ^ 2 = ⊥) (h : sp (AddMonoidAlgebra A X) ⟶ G)
    (hh : pull G (inr X X) h / pull G (inl X X + inr X X) h * pull G (inl X X) h ∈
      redKer (R := A) G (J.map (algebraMap A (AddMonoidAlgebra A (X × X))))) :
    ∃ κ ∈ redKer (R := A) G (J.map (algebraMap A (AddMonoidAlgebra A X))),
      pull G (inl X X + inr X X) (h / κ) = pull G (inl X X) (h / κ) * pull G (inr X X) (h / κ) := by
  have e1 : ((AddMonoidHom.fst X X).prod (AddMonoidHom.id (X × X))).comp (AddMonoidHom.inr X X) =
      (AddMonoidHom.inr X (X × X)).comp (AddMonoidHom.inr X X) := AddMonoidHom.ext fun y => by simp
  have e2 : ((AddMonoidHom.fst X X).prod ((AddMonoidHom.snd X X).prod (AddMonoidHom.snd X X))).comp
      (AddMonoidHom.inr X X) = (AddMonoidHom.inr X (X × X)).comp
        (AddMonoidHom.inl X X + AddMonoidHom.inr X X) := AddMonoidHom.ext fun y => by simp
  have e3 : (prodMap (AddMonoidHom.id X) (AddMonoidHom.inl X X)).comp (AddMonoidHom.inr X X) =
      (AddMonoidHom.inr X (X × X)).comp (AddMonoidHom.inl X X) := AddMonoidHom.ext fun y => by simp
  have e4 : ((AddMonoidHom.fst X X).prod ((AddMonoidHom.snd X X).prod (AddMonoidHom.snd X X))).comp
      (AddMonoidHom.inl X X + AddMonoidHom.inr X X) =
      ((AddMonoidHom.fst X X).prod (AddMonoidHom.id (X × X))).comp
        (AddMonoidHom.inl X X + AddMonoidHom.inr X X) := AddMonoidHom.ext fun y => by simp
  have e5 : (prodMap (AddMonoidHom.id X) (AddMonoidHom.inl X X)).comp
      (AddMonoidHom.inl X X + AddMonoidHom.inr X X) =
      ((AddMonoidHom.fst X X).prod (AddMonoidHom.id (X × X))).comp (AddMonoidHom.inl X X) :=
    AddMonoidHom.ext fun y => by simp
  have e6 : (prodMap (AddMonoidHom.id X) (AddMonoidHom.inl X X)).comp (AddMonoidHom.inl X X) =
      ((AddMonoidHom.fst X X).prod ((AddMonoidHom.snd X X).prod (AddMonoidHom.snd X X))).comp
        (AddMonoidHom.inl X X) := AddMonoidHom.ext fun y => by simp
  obtain ⟨κ, hκ⟩ := exists_coboundary hv hJ ⟨_, hh⟩ (by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_div, Subgroup.coe_one, coe_pullKer, map_mul, map_div,
      pull_pull]
    rw [e1, e2, e3, e4, e5, e6]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul, ofMul_one]
    abel)
  refine ⟨κ.1, κ.2, ?_⟩
  have h1 := congrArg (fun z => Additive.ofMul (Subtype.val z)) hκ
  simp only [Subgroup.coe_mul, Subgroup.coe_div, coe_pullKer, ofMul_div, ofMul_mul] at h1
  rw [map_div, map_div, map_div]
  apply Additive.ofMul.injective
  simp only [ofMul_div, ofMul_mul]
  rw [← sub_eq_zero] at h1 ⊢
  rw [← h1]
  abel
end GlobalTheory.TorusDefect
