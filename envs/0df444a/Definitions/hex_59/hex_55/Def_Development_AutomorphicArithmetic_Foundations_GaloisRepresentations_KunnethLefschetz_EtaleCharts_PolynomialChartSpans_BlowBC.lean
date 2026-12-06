-- Prove2me | Definitions.hex_59.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowBC
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowBC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T17:49:35.05966+00:00
-- url     : https://prove2.me/theorems/59558ae7-5b71-5a27-85d2-9c4488e731fc
-- title:
--   Blow BC
-- statement:
--   Definitions and structural lemmas for Blow BC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/BlowBC.lean

import Definitions.hex_f5.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_BlowOfBl
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PresBC
import Definitions.hex_84.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_CoordBC
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_3a.hex_f4.Thm_UpperTheory_Gal_KunnethLefschetz_G_coordBC
import Theorems.hex_dd.hex_f5.Thm_UpperTheory_Gal_KunnethLefschetz_G_presBC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.Onto TopologicalSpace
namespace UpperTheory.Gal.KunnethLefschetz.G
variable {W Z Y W' Z' Y' : Scheme.{0}}
def secPb (D : E.LineData Y) (c : Y' ⟶ Y) (C : Y.Opens) (σ : (C : Scheme.{0}) ⟶ D.Y) (hσ : σ ≫ D.f = C.ι) :
    ((c ⁻¹ᵁ C : Y'.Opens) : Scheme.{0}) ⟶ (D.pb c).Y :=
  pullback.lift (f := D.f) (g := c) ((c ∣_ C) ≫ σ) (c ⁻¹ᵁ C).ι (by rw [Category.assoc, hσ, morphismRestrict_ι])
lemma mem_C {A : Type} [CommRing A] (T : Set A) (x : A) :
    MvPolynomial.C x ∈ Ideal.span ((MvPolynomial.C : A →+* MvPolynomial Empty A) '' T) ↔ x ∈ Ideal.span T := by
  constructor
  · intro h
    let g : MvPolynomial Empty A →+* A := MvPolynomial.eval₂Hom (RingHom.id A) Empty.elim
    have hg : ∀ y, g (MvPolynomial.C y) = y := fun y => MvPolynomial.eval₂Hom_C _ _ _
    have := Ideal.mem_map_of_mem g h
    rw [Ideal.map_span, Set.image_image] at this
    simpa only [hg, Set.image_id'] using this
  · intro h
    have := Ideal.mem_map_of_mem (MvPolynomial.C : A →+* MvPolynomial Empty A) h
    rwa [Ideal.map_span] at this
lemma app_zero (g : W' ⟶ Z') (U : Z'.Opens) (O : W'.Opens) (e : O = g ⁻¹ᵁ U) (h : O ≤ g ⁻¹ᵁ U) (x : Γ(Z', U)) :
    (g.appLE U O h).hom x = 0 ↔ (g.app U).hom x = 0 := by
  subst e
  rw [Scheme.Hom.app_eq_appLE]
lemma ker_pb {i : W ⟶ Z} {i' : W' ⟶ Z'} {a : Z' ⟶ Z} {b : W' ⟶ W} (h : IsPullback b i' i a) [IsClosedImmersion i]
    (V : Z.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen (a ⁻¹ᵁ V)) (T : Set Γ(Z, V))
    (hk : RingHom.ker (i.app V).hom = Ideal.span T) :
    RingHom.ker (i'.app (a ⁻¹ᵁ V)).hom = Ideal.span ((a.app V).hom '' T) := by
  have e : b ⁻¹ᵁ (i ⁻¹ᵁ V) = i' ⁻¹ᵁ (a ⁻¹ᵁ V) := by
    change (b ≫ i) ⁻¹ᵁ V = (i' ≫ a) ⁻¹ᵁ V
    rw [h.w]
  have ev : ∀ (x : Γ(Z, V)) (u : Empty → Γ(W, i ⁻¹ᵁ V)),
      MvPolynomial.eval₂Hom (i.appLE V (i ⁻¹ᵁ V) le_rfl).hom u (MvPolynomial.C x) = (i.app V).hom x := by
    intro x u
    rw [MvPolynomial.eval₂Hom_C, Scheme.Hom.app_eq_appLE]
  have P := presBC i i' a b h V (i ⁻¹ᵁ V) le_rfl hV (hV.preimage i) hV' e.le Empty Empty.elim
    ((MvPolynomial.C : Γ(Z, V) →+* _) '' T) ?_ ?_
  · ext x
    have hs : MvPolynomial.map (a.app V).hom '' ((MvPolynomial.C : Γ(Z, V) →+* _) '' T) =
        (MvPolynomial.C : Γ(Z', a ⁻¹ᵁ V) →+* MvPolynomial Empty Γ(Z', a ⁻¹ᵁ V)) '' ((a.app V).hom '' T) := by
      simp [Set.image_image, MvPolynomial.map_C]
    rw [RingHom.mem_ker, ← app_zero i' _ _ e e.le, ← mem_C, ← hs, ← P.2.2, RingHom.mem_ker, MvPolynomial.eval₂Hom_C]
  · intro y
    obtain ⟨x, rfl⟩ := i.app_surjective V hV y
    exact ⟨MvPolynomial.C x, ev x _⟩
  · ext p
    obtain ⟨x, rfl⟩ := MvPolynomial.C_surjective Empty p
    rw [RingHom.mem_ker, ev, mem_C, ← hk, RingHom.mem_ker]
lemma rel_pb {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {d : ℕ} (t : Fin d → A) (k : Fin d) :
    MvPolynomial.map g '' (insert (MvPolynomial.X k - 1)
      (Set.range fun j => MvPolynomial.C (t j) - MvPolynomial.C (t k) * MvPolynomial.X j) : Set (MvPolynomial (Fin d) A)) =
    insert (MvPolynomial.X k - 1) (Set.range fun j => MvPolynomial.C (g (t j)) - MvPolynomial.C (g (t k)) * MvPolynomial.X j) := by
  rw [Set.image_insert_eq, ← Set.range_comp]
  simp [Function.comp_def]
lemma hE_pb {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K') {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z}
    {π : Y ⟶ Z} {d : ℕ} {q' : Z' ⟶ Spec (CommRingCat.of K')} {a : Z' ⟶ Z}
    (hq : IsPullback a q' q (Spec.map (CommRingCat.ofHom φ))) {V : Z.Opens} (B : CrystallineSemistableComparison.Onto.BChart q i π d V) :
    IsAffineOpen (a ⁻¹ᵁ V) ∧ (MvPolynomial.eval₂Hom (Pb.strV q' (a ⁻¹ᵁ V)) fun s => (a.app V).hom (Sum.elim B.x B.t s)).Etale :=
  coordBC K K' φ q q' a hq V B.affine _ _ B.etale
lemma hle_pb {π : Y ⟶ Z} {π' : Y' ⟶ Z'} {a : Z' ⟶ Z} {c : Y' ⟶ Y} (hc : IsPullback c π' π a) {V : Z.Opens}
    {C : Y.Opens} (h : C ≤ π ⁻¹ᵁ V) : c ⁻¹ᵁ C ≤ π' ⁻¹ᵁ (a ⁻¹ᵁ V) := fun y hy => by
  have h1 : π (c y) ∈ V := h hy
  have h2 : a (π' y) = π (c y) := by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hc.w]
  change a (π' y) ∈ V
  rw [h2]
  exact h1
def chartPb {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K') {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z}
    {π : Y ⟶ Z} {d : ℕ} {q' : Z' ⟶ Spec (CommRingCat.of K')} {i' : W' ⟶ Z'} {π' : Y' ⟶ Z'} {a : Z' ⟶ Z} {b : W' ⟶ W}
    {c : Y' ⟶ Y} (hq : IsPullback a q' q (Spec.map (CommRingCat.ofHom φ))) (hb : IsPullback b i' i a)
    (hc : IsPullback c π' π a) (hi : IsClosedImmersion i) {V : Z.Opens} (B : CrystallineSemistableComparison.Onto.BChart q i π d V) :
    CrystallineSemistableComparison.Onto.BChart q' i' π' d (a ⁻¹ᵁ V) where
  affine := (hE_pb φ hq B).1
  n := B.n
  x := fun s => (a.app V).hom (B.x s)
  t := fun s => (a.app V).hom (B.t s)
  etale := by
    convert (hE_pb φ hq B).2 using 2
    ext s
    cases s <;> rfl
  ker := by
    rw [ker_pb hb V B.affine (hE_pb φ hq B).1 _ B.ker, ← Set.range_comp]
    rfl
  C := fun k => c ⁻¹ᵁ B.C k
  C_aff := fun k => (presBC π π' a c hc V (B.C k) (B.C_le k) B.affine (B.C_aff k) (hE_pb φ hq B).1 (hle_pb hc (B.C_le k))
    (Fin d) (B.u k) _ (B.surj k) (B.rel k)).1
  C_le := fun k => hle_pb hc (B.C_le k)
  C_cover := fun y hy => by
    have h2 : a (π' y) = π (c y) := by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hc.w]
    have h1 : c y ∈ π ⁻¹ᵁ V := by
      change π (c y) ∈ V
      rw [← h2]
      exact hy
    obtain ⟨k, h3⟩ := Opens.mem_iSup.1 (B.C_cover h1)
    exact Opens.mem_iSup.2 ⟨k, h3⟩
  u := fun k j => (c.app (B.C k)).hom (B.u k j)
  surj := fun k => (presBC π π' a c hc V (B.C k) (B.C_le k) B.affine (B.C_aff k) (hE_pb φ hq B).1 (hle_pb hc (B.C_le k))
    (Fin d) (B.u k) _ (B.surj k) (B.rel k)).2.1
  rel := fun k => by
    rw [(presBC π π' a c hc V (B.C k) (B.C_le k) B.affine (B.C_aff k) (hE_pb φ hq B).1 (hle_pb hc (B.C_le k))
      (Fin d) (B.u k) _ (B.surj k) (B.rel k)).2.2, rel_pb]
  inter := fun k j => by
    rw [← Scheme.Hom.preimage_basicOpen, ← B.inter]
    rfl
end UpperTheory.Gal.KunnethLefschetz.G


