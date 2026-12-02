-- Prove2me | solution 1 for GlobalTheory.polAV_iso_extends_of_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:36:09.877901+00:00
-- url     : https://prove2.me/submissions/831de7d2-aecb-4c9f-8a5b-d35bf76d3bc9

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOpenNonzeroLocusOfUniversallyClosed
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
import Definitions.hex_dd.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldIntegralClosurePadicInt
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Theorems.hex_e9.hex_6c.Thm_GlobalTheory_PolExtend_exists_normalised_iso
import Theorems.hex_21.hex_6e.Thm_GlobalTheory_PolExtend_exists_iso_of_rel
import Theorems.hex_6a.hex_a9.Thm_GlobalTheory_PolExtend_eSec_fst
import Theorems.hex_98.hex_97.Thm_GlobalTheory_PolExtend_eSec_comp
import Theorems.hex_46.hex_60.Thm_GlobalTheory_PolExtend_existsUnique_rel_generic
import Theorems.hex_ee.hex_76.Thm_GlobalTheory_Algebraise_exists_swap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_bb.hex_77.Thm_GlobalTheory_ExtUnique_isMonHom_of_pullback
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_ExtUnique_pullback_map_left_fst
import Theorems.hex_d9.hex_c1.Thm_GlobalTheory_ExtUnique_spec_fractionRing
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory.PolExtend GlobalTheory.Algebraise
namespace GlobalTheory
theorem _root_.solution : Laws → Laws2 → ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [IsLocalRing R] (P P' : PolAV (Sp R)) (ψ : (Over.pullback (jK R)).obj P'.A ≅ (Over.pullback (jK R)).obj P.A), IsMonHom ψ.hom → LBIso (P'.L.pull (pullback.fst P'.A.hom (jK R))) (P.L.pull (ψ.hom.left ≫ pullback.fst P.A.hom (jK R))) → (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → ∃ Ψ : P'.A ≅ P.A, IsMonHom Ψ.hom ∧ (Over.pullback (jK R)).map Ψ.hom = ψ.hom ∧ LBIso P'.L (P.L.pull Ψ.hom.left) := by
  intro hl _ R _ _ _ _ _ P P' ψ hψ ⟨v₀, hv₀⟩ hext
  have chart : ∀ Q : PolAV (Sp R), ∃ j, ∀ s, eSec Q.A s ∈ Q.L.U j := fun Q => by
    obtain ⟨j, hj⟩ := exists_chart Q.isLB (eSec Q.A (IsLocalRing.closedPoint R))
    exact ⟨j, fun s => ((IsLocalRing.specializes_closedPoint s).map (eSec Q.A).continuous).mem_open
      (Q.L.U j).isOpen hj⟩
  obtain ⟨j₀, h₀⟩ := chart P
  obtain ⟨j₀', h₀'⟩ := chart P'
  have e₁ : eSec ((Over.pullback (jK R)).obj P'.A) ≫ ψ.hom.left ≫ pullback.fst P.A.hom (jK R) =
      jK R ≫ eSec P.A := by
    rw [← Category.assoc, eSec_comp ψ.hom, eSec_fst]
  obtain ⟨v, hv, hn⟩ := exists_normalised_iso v₀ hv₀ (π := pullback.snd P'.A.hom (jK R))
    (eU := eSec ((Over.pullback (jK R)).obj P'.A)) (Over.w η[(Over.pullback (jK R)).obj P'.A]) (j₀ := j₀) (j₀' := j₀')
    (fun t => (congrArg (fun q => q t ∈ P.L.U j₀) e₁).mpr (h₀ _))
    (fun t => (congrArg (fun q => q t ∈ P'.L.U j₀') (eSec_fst (jK R) P'.A)).mpr (h₀' _))
  have hi : ψ.hom.left ≫ ψ.inv.left = 𝟙 _ := by rw [← Over.comp_left, Iso.hom_inv_id]; rfl
  have ih : ψ.inv.left ≫ ψ.hom.left = 𝟙 _ := by rw [← Over.comp_left, Iso.inv_hom_id]; rfl
  have eA : ψ.inv.left ≫ ψ.hom.left ≫ pullback.fst P.A.hom (jK R) = pullback.fst P.A.hom (jK R) := by
    rw [← Category.assoc, ih, Category.id_comp]
  have eB : ψ.hom.left ≫ ψ.inv.left ≫ pullback.fst P'.A.hom (jK R) = pullback.fst P'.A.hom (jK R) := by
    rw [← Category.assoc, hi, Category.id_comp]
  obtain ⟨u, hu, hu'⟩ := exists_swap _ _ v hv ψ.inv.left (pullback.fst P.A.hom (jK R))
    (ψ.inv.left ≫ pullback.fst P'.A.hom (jK R)) eA rfl
  have e₂ : eSec ((Over.pullback (jK R)).obj P.A) ≫ ψ.inv.left ≫ pullback.fst P'.A.hom (jK R) =
      jK R ≫ eSec P'.A := by
    rw [← Category.assoc, eSec_comp ψ.inv, eSec_fst]
  obtain ⟨Ψ, hΨ, hw⟩ := exists_iso_of_rel hl.ample P P' _ _ v hv
    (by
      have : ψ.hom.left ≫ pullback.snd P.A.hom (jK R) = pullback.snd P'.A.hom (jK R) := Over.w ψ.hom
      erw [Category.assoc, pullback.condition, reassoc_of% this, pullback.condition])
    (existsUnique_rel_generic hext P P' ψ.hom rfl v hv h₀ h₀' hn) fun n a => by
      have H := existsUnique_rel_generic hext P' P ψ.inv rfl u hu h₀' h₀ (fun T κ z => by
        rw [hu' T _ z j₀ j₀' ((congrArg (fun q => q (κ z) ∈ P.L.U j₀) (eSec_fst (jK R) P.A)).mpr (h₀ _))
          ((congrArg (fun q => q (κ z) ∈ P'.L.U j₀') e₂).mpr (h₀' _))]
        erw [Category.assoc, eSec_comp ψ.inv, hn, inv_one]) n a
      refine (existsUnique_congr fun b => ⟨fun h e Z r z j j' hj hj' => ?_, fun h e Z r z j' j hj' hj => ?_⟩).1 H
      · have m' := (congrArg (fun q : Z ⟶ P'.A.left => q z ∈ P'.L.U j') (congrArg (r ≫ ·) eB)).mpr hj'
        have := h e Z (r ≫ ψ.hom.left) z j' j m' hj
        rw [hu' Z (r ≫ ψ.hom.left) z j j' hj m'] at this
        simp only [Category.assoc] at this
        rw [eB, hi] at this
        erw [Category.comp_id] at this
        beta_reduce
        rw [this, ← _root_.mul_assoc, ← mul_pow, Units.mul_inv, one_pow, _root_.one_mul]
      · have m := (congrArg (fun q : Z ⟶ P.A.left => q z ∈ P.L.U j) (congrArg (r ≫ ·) eA)).mpr hj
        have := h e Z (r ≫ ψ.inv.left) z j j' m hj'
        simp only [Category.assoc] at this
        rw [eA] at this
        beta_reduce
        rw [hu' Z r z j j' hj hj', this, ← _root_.mul_assoc, ← mul_pow, Units.inv_mul, one_pow, _root_.one_mul]
  have hF : (Over.pullback (jK R)).map Ψ.hom = ψ.hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (ExtUnique.pullback_map_left_fst (jK R) Ψ.hom).trans hΨ.symm
    · exact (Over.w _).trans (Over.w _).symm
  obtain ⟨_, _⟩ := ExtUnique.spec_fractionRing R (FractionRing R)
  have := P'.isAb.smooth
  have := P.isAb.proper
  exact ⟨Ψ, ExtUnique.isMonHom_of_pullback (jK R) Ψ.hom (hF ▸ hψ), hF, hw⟩
end GlobalTheory
