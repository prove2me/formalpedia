-- Prove2me | solution 1 for GlobalTheory.TripleOut.exists_triple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:52:39.822689+00:00
-- url     : https://prove2.me/submissions/999015b7-7c08-4f59-882c-616c7721be71

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_25.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointsAndLocalRegularity
import Definitions.hex_9f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSabExtension
import Definitions.hex_a2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHomExtensionSemiAbelianNormal
import Definitions.hex_48.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnOfPowOne
import Theorems.hex_a7.hex_ab.Thm_GlobalTheory_TripleOut_hasTheta
import Theorems.hex_3a.hex_da.Thm_GlobalTheory_TripleOut_splitFib
import Theorems.hex_17.hex_49.Thm_GlobalTheory_TripleOut_adj_pull
import Theorems.hex_e5.hex_39.Thm_GlobalTheory_TripleOut_pull_graph
import Theorems.hex_25.hex_93.Thm_GlobalTheory_TripleOut_adj_extend
import Theorems.hex_b3.hex_d1.Thm_GlobalTheory_TripleOut_prim_extend
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_72.hex_4d.Thm_GlobalTheory_ExtUnique_dense_open
import Theorems.hex_ac.hex_09.Thm_GlobalTheory_ExtUnique_existsUnique_oAct_of_isGrpPullback
import Theorems.hex_96.hex_f5.Thm_GlobalTheory_ExtUnique_flat_and_isSeparated_of_isSemiAbelian
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_ExtUnique_pullback_map_left_fst
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_43.hex_57.Thm_GlobalTheory_TripleExt_cls_cube
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_fa.hex_72.Thm_GlobalTheory_ZH_RatModel_flat_int
import Theorems.hex_03.hex_c4.Thm_GlobalTheory_ZH_RatModel_locallyOfFiniteType_int
import Theorems.hex_d0.hex_1c.Thm_GlobalTheory_existsUnique_hom_extension_semiAbelian_normal
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TripleOut
open GlobalTheory.CechPic GlobalTheory.TripleExt
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.TripleOut
theorem _root_.solution : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J) (Z : ZHOut ρ M U₀ EE) (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Host E) (act : OAct (NumberField.RingOfIntegers E) ρ.P.A), S.Over₀ M U₀ → (∀ a, LBIso (cubeLB ρ.P.A ![fst _ _ ≫ act.act a, snd _ _] ρ.P.L) (cubeLB ρ.P.A ![fst _ _, snd _ _ ≫ act.act (H.bar a)] ρ.P.L)) → LBIso ρ.P.L (cubeLB ρ.P.A ![𝟙 _, act.act H.w0] ρ.P.L) → ∃ (act' : OAct (NumberField.RingOfIntegers E) Z.G) (h₂ : _) (h₃ : _), (∀ a, ((Over.pullback Z.u₀).map (act.act a)).left ≫ Z.φ = Z.φ ≫ (act'.act a).left) ∧ (GlobalTheory.Models.AbOpen Z.G → GlobalTheory.Models.Good (SAB.mk (H := H) Z.G Z.semi act' Z.L Z.cub Z.sym h₂ h₃)) := by
  intro hD o Ω _ _ _ _ S ρ M U₀ EE Z E _ _ _ H act hO hadj hprim
  have := (inferInstance : ArithBase o Ω).ft
  have := (inferInstance : ArithBase o Ω).char
  have := M.locallyOfFiniteType_int
  have hfl := M.flat_int (M.s ≫ spMap (algebraMap ℤ o))
  have : IsLocallyNoetherian M.Z := LocallyOfFiniteType.isLocallyNoetherian (M.s ≫ spMap (algebraMap ℤ o))
  have := ρ.P.isAb.comm
  have : Nonempty U₀.toScheme := hO.ne.to_subtype
  have hd : Dense (U₀ : Set M.Z) := U₀.isOpen.dense hO.ne
  obtain ⟨_, _⟩ := ExtUnique.dense_open U₀ hd
  obtain ⟨_, _⟩ := ExtUnique.flat_and_isSeparated_of_isSemiAbelian Z.G Z.semi
  let act₀ := Geo.Tor.OAct.pullback Z.u₀ ρ.P.A act
  obtain ⟨act', hact, -⟩ := ExtUnique.existsUnique_oAct_of_isGrpPullback Z.cart act₀ fun x => by
    obtain ⟨e, he, he'⟩ := grpPullback_iso Z.cart (isGrpPullback_pullback Z.G U₀.ι)
    have := act₀.hom x
    obtain ⟨F, ⟨-, hF⟩, -⟩ := GlobalTheory.existsUnique_hom_extension_semiAbelian_normal hD M.Z U₀ U₀.ι ⟨hO.normal, _, inferInstance, hfl⟩ inferInstance inferInstance
      inferInstance inferInstance Z.G Z.G Z.semi Z.semi (e.inv ≫ act₀.act x ≫ e.hom) inferInstance
    refine ⟨F, ?_⟩
    rw [← he', Category.assoc, ← ExtUnique.pullback_map_left_fst, hF, ← Category.assoc, ← Category.assoc,
      ← Over.comp_left, ← Over.comp_left, Iso.hom_inv_id_assoc]
  have hp := isGrpPullback_pullback ρ.P.A Z.u₀
  have ha : ∀ x, (act₀.act x).left ≫ pullback.fst ρ.P.A.hom Z.u₀ = pullback.fst ρ.P.A.hom Z.u₀ ≫ (act.act x).left :=
    fun x => ExtUnique.pullback_map_left_fst _ _
  have hc : pull Z.φ (cls Z.L.L Z.L.isLB) = pull (pullback.fst ρ.P.A.hom Z.u₀) (cls ρ.P.L ρ.P.isLB) :=
    (cls_eq_iff (pull_isLB Z.L.isLB _) (pull_isLB ρ.P.isLB _)).2 ⟨Z.w, Z.w_gen⟩
  refine ⟨act', fun b => ?_, ?_, hact, fun h => ⟨h, splitFib Z, hasTheta Z hO.div⟩⟩
  · refine (cls_eq_iff (isLB_cube _ Z.L.isLB) (isLB_cube _ Z.L.isLB)).1 ?_
    rw [cls_cube _ Z.L.isLB, cls_cube _ Z.L.isLB]
    have := act'.hom b
    have := act'.hom (H.bar b)
    have h₀ := (cls_eq_iff (isLB_cube _ ρ.P.isLB) (isLB_cube _ ρ.P.isLB)).2 (hadj b)
    rw [cls_cube _ ρ.P.isLB, cls_cube _ ρ.P.isLB] at h₀
    refine adj_extend hO.normal Z.semi Z.cart (hact b) (hact (H.bar b)) _ fun y₁ y₂ => ?_
    rw [hc]
    exact adj_pull hp (ha b) (ha (H.bar b)) _ h₀ y₁ y₂
  · refine (cls_eq_iff Z.L.isLB (isLB_cube _ Z.L.isLB)).1 ?_
    rw [cls_cube _ Z.L.isLB]
    have := act'.hom H.w0
    have h₀ := (cls_eq_iff ρ.P.isLB (isLB_cube _ ρ.P.isLB)).2 hprim
    rw [cls_cube _ ρ.P.isLB] at h₀
    refine prim_extend hO.normal Z.semi Z.cart (hact H.w0) _
      ((cls_eq_zero_iff (pull_isLB Z.L.isLB _)).2 ⟨Z.L.rig, Z.L.rigGen⟩) ?_
    rw [hc]
    exact (congrArg (pull _) h₀).trans (pull_graph hp (ha H.w0) _)
end GlobalTheory.TripleOut
