-- Prove2me | solution 1 for UpperTheory.V.W.exists_determinantPair_over_algebraicIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:06:24.563228+00:00
-- url     : https://prove2.me/submissions/bd708e22-9e51-4232-98c1-44e0aaabde35

import Definitions.hex_34.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_Inertia
import Definitions.hex_ce.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_GroupDeterminantExistsUniqueDescentOfInjective
import Definitions.hex_48.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsAlgebraicPointOfGroupDeterminant
import Definitions.hex_89.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoFinite
import Definitions.hex_c5.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmap
import Definitions.hex_de.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGext
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
import Definitions.hex_6d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepCont
import Definitions.hex_6b.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_ChiApi
import Definitions.hex_93.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_FormRep
import Definitions.hex_7d.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_PolarIffLam
import Definitions.hex_83.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_StarApi
import Definitions.hex_14.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_OElRep
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_3d.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_QuotientBasisFiniteModule
import Definitions.hex_84.hex_bd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_QuotientBasisFiniteDimensional
import Definitions.hex_a8.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MonicNormLtOne
import Definitions.hex_e3.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsDeterminantPairOverAlgebraicIntegers
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0b.hex_e2.Thm_GlobalTheory_CompactRepField_exists_finiteDimensional_entries_mem
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_63.hex_5f.Thm_UpperTheory_Reformulated_B_FiniteModuleImageInFiniteExtension_qb_fdmod
import Theorems.hex_0f.hex_e9.Thm_UpperTheory_Reformulated_B_MonicNormLtOne_mc_norm_lt
import Theorems.hex_43.hex_3d.Thm_UpperTheory_Reformulated_B_QuotientBasisFiniteDimensional_qb_fd
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_17.hex_54.Thm_UpperTheory_V_Alg_co_finite
import Theorems.hex_60.hex_ed.Thm_UpperTheory_V_AlgebraTools_Det_chiApi
import Theorems.hex_11.hex_e8.Thm_UpperTheory_V_AlgebraTools_Det_formRep
import Theorems.hex_23.hex_a5.Thm_UpperTheory_V_AlgebraTools_Det_oElRep
import Theorems.hex_55.hex_52.Thm_UpperTheory_V_AlgebraTools_Det_polarIffLam
import Theorems.hex_fb.hex_02.Thm_UpperTheory_V_AlgebraTools_Det_repApi
import Theorems.hex_ad.hex_90.Thm_UpperTheory_V_AlgebraTools_Det_repCont
import Theorems.hex_10.hex_51.Thm_UpperTheory_V_AlgebraTools_Det_starApi
import Theorems.hex_6f.hex_16.Thm_UpperTheory_V_CA_d_gext
import Theorems.hex_07.hex_72.Thm_UpperTheory_V_CA_d_gmap
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_e7.hex_77.Thm_UpperTheory_V_W_exists_algebraicPoint_of_groupDeterminant
import Theorems.hex_0f.hex_95.Thm_UpperTheory_V_W_groupDeterminant_existsUnique_descent_of_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
section SlopeTestRemainingChoices
open Polynomial
private theorem qb_norm_lt {l : ℕ} [Fact l.Prime] {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℤ_[l] R]
    (y : R →ₐ[ℤ_[l]] PadicAlgCl l) (a : R) (ha : a ∈ maximalIdeal R) : ‖y a‖ < 1 :=
  _root_.UpperTheory.Reformulated.B.MonicNormLtOne.mc_norm_lt y a ha
end SlopeTestRemainingChoices
private theorem qb_fd {l : ℕ} [Fact l.Prime] {ι : Type} [Finite ι] (f : ι → PadicAlgCl l) :
    ∃ K : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] K ∧ ∀ i, f i ∈ K :=
  _root_.UpperTheory.Reformulated.B.QuotientBasisFiniteDimensional.qb_fd f
private theorem qb_fdmod {l : ℕ} [Fact l.Prime] {M : Type} [AddCommGroup M] [Module ℤ_[l] M] [Module.Finite ℤ_[l] M]
    (f : M →ₗ[ℤ_[l]] PadicAlgCl l) :
    ∃ K : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] K ∧ ∀ x, f x ∈ K :=
  _root_.UpperTheory.Reformulated.B.FiniteModuleImageInFiniteExtension.qb_fdmod f
section Ring
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)]
private theorem qb_ring [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K]
    (hK : ∀ c, algebraMap O (PadicAlgCl l) c ∈ K) :
    ∃ (A : Subalgebra O (PadicAlgCl l)) (_ : IsCO O A), (∀ x, x ∈ A ↔ x ∈ K ∧ ∃ c : O, ‖x - algebraMap O _ c‖ < 1) ∧
      ∀ a : A, a ∈ maximalIdeal A ↔ ‖(a : PadicAlgCl l)‖ < 1 := by
  let A := qbRing K hK
  have hu : ∀ a : A, IsUnit a ↔ ¬ ‖(a : PadicAlgCl l)‖ < 1 := by
    rintro ⟨x, hx, c, hc⟩
    have hx1 := qb_le' hc
    constructor
    · intro h hlt
      obtain ⟨⟨y, hy, d, hd⟩, h1⟩ := h.exists_right_inv
      have h2 : x * y = 1 := congrArg Subtype.val h1
      have h3 : ‖x * y‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (qb_le' hd)).trans_lt hlt
      rw [h2, norm_one] at h3
      exact lt_irrefl _ h3
    · intro h
      have h1 : ‖x‖ = 1 := le_antisymm hx1 (not_lt.1 h)
      have h0 : x ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
      have hcu : IsUnit c := by
        by_contra hn
        have h2 := qb_norm_lt (IsScalarTower.toAlgHom ℤ_[l] O (PadicAlgCl l)) c hn
        have h3 : x = (x - algebraMap O _ c) + algebraMap O _ c := by ring
        apply h
        show ‖x‖ < 1
        rw [h3]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hc h2)
      obtain ⟨d, hd⟩ := hcu.exists_right_inv
      have hd' : algebraMap O (PadicAlgCl l) c * algebraMap O _ d = 1 := by rw [← map_mul, hd, map_one]
      refine IsUnit.of_mul_eq_one ⟨x⁻¹, inv_mem hx, d, ?_⟩ (Subtype.ext (mul_inv_cancel₀ h0))
      have h4 : x⁻¹ - algebraMap O _ d = -(x - algebraMap O _ c) * (x⁻¹ * algebraMap O _ d) := by
        have h5 := mul_inv_cancel₀ h0
        linear_combination (-x⁻¹) * hd' + algebraMap O _ d * h5
      rw [h4, norm_mul, norm_neg, norm_mul, norm_inv, h1, inv_one, one_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (qb_le d)).trans_lt hc
  haveI : IsLocalRing A := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rw [hu, hu]
    by_contra hn
    push Not at hn
    have h1 : ‖(a : PadicAlgCl l) + (1 - a : A)‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hn.1 hn.2)
    simp at h1
  have hm : ∀ a : A, a ∈ maximalIdeal A ↔ ‖(a : PadicAlgCl l)‖ < 1 := fun a => by
    rw [mem_maximalIdeal, mem_nonunits_iff, hu, not_not]
  haveI : Module.Finite ℤ_[l] (integralClosure ℤ_[l] K) := IsIntegralClosure.finite ℤ_[l] ℚ_[l] K _
  let j : A →ₗ[ℤ_[l]] integralClosure ℤ_[l] K :=
    { toFun := fun a => ⟨⟨a.1, a.2.1⟩, (isIntegral_algHom_iff (K.val.restrictScalars ℤ_[l]) Subtype.val_injective).1
        ((qb_intIff _).2 (qb_le' a.2.2.choose_spec))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : Module.Finite ℤ_[l] A := Module.Finite.of_injective j fun a b h =>
    Subtype.ext (congrArg (fun z : integralClosure ℤ_[l] K => ((z : K) : PadicAlgCl l)) h)
  haveI : Module.Finite O A := Module.Finite.of_restrictScalars_finite ℤ_[l] O A
  refine ⟨A, co_finite O O A fun x => ?_, fun _ => Iff.rfl, hm⟩
  obtain ⟨c, hc⟩ := x.2.2
  exact ⟨c, (hm _).2 hc⟩
omit [Module.Finite ℤ_[l] O] [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] in
private theorem qb_adic (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (A : Subalgebra O (PadicAlgCl l)) [IsCO O A]
    (hA : ∀ x, x ∈ A ↔ x ∈ K ∧ ∃ c : O, ‖x - algebraMap O _ c‖ < 1)
    (hm : ∀ a : A, a ∈ maximalIdeal A ↔ ‖(a : PadicAlgCl l)‖ < 1) {Γ : Type} [TopologicalSpace Γ] (f : Γ → A)
    (hf : Continuous fun g => (f g : PadicAlgCl l)) : AdicCont (maximalIdeal A) f := by
  intro N
  have hl0 : (l : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hl : (l : A) ∈ maximalIdeal A := by
    rw [hm]
    have := qb_norm_lt (Algebra.ofId ℤ_[l] (PadicAlgCl l)) l (by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _)
    simpa using this
  have key : ∀ a : A, ‖(a : PadicAlgCl l)‖ < ‖(l : PadicAlgCl l) ^ N‖ → a ∈ maximalIdeal A ^ N := by
    intro a ha
    have h1 : (a : PadicAlgCl l) / (l : PadicAlgCl l) ^ N ∈ A := by
      refine (hA _).2 ⟨div_mem ((hA _).1 a.2).1 (pow_mem (natCast_mem _ _) _), 0, ?_⟩
      rw [map_zero, sub_zero, norm_div, div_lt_one (norm_pos_iff.2 (pow_ne_zero _ hl0))]
      exact ha
    have h2 : a = ⟨_, h1⟩ * (l : A) ^ N := Subtype.ext (by
      push_cast
      field_simp)
    rw [h2]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hl N)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y => ‖(f y : PadicAlgCl l) - f x‖ := (hf.sub continuous_const).norm
  have h2 := hc.continuousAt (x := x) |>.eventually_lt (continuousAt_const (y := ‖(l : PadicAlgCl l) ^ N‖))
    (by simpa using norm_pos_iff.2 (pow_ne_zero N hl0))
  filter_upwards [h2] with y hy
  exact Ideal.Quotient.eq.mpr (key _ hy)
omit [Module.Finite ℤ_[l] O] [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] in
private theorem qb_res (A : Subalgebra O (PadicAlgCl l)) [IsCO O A]
    (hm : ∀ a : A, a ∈ maximalIdeal A ↔ ‖(a : PadicAlgCl l)‖ < 1) (a : A) (y : ResidueField O)
    (h : ∀ c : O, residue O c = y → ‖(a : PadicAlgCl l) - algebraMap O _ c‖ < 1) : res O A a = y := by
  obtain ⟨c, rfl⟩ := residue_surjective y
  have h1 := (res_eq_zero_iff O A _).2 ((hm (a - algebraMap O A c)).2 (h c rfl))
  rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h1
end Ring
private theorem qb_field {l : ℕ} [Fact l.Prime] (F : GFrame l) {n : ℕ} (ρ : F.G₀ →* GL (Fin n) (PadicAlgCl l))
    (ψ : ∀ v, Fin n → F.Gv v →* (PadicAlgCl l)ˣ) (hρ : ∀ a b, Continuous fun g => mat ρ g a b)
    (hf : ∀ v, HasFlag (ρ.comp (F.φ v)) (ψ v)) :
    (∀ v i, Continuous fun g => ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l)) ∧
    ∃ K : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] K ∧
      (∀ i g, (GDet.ofRep (mat ρ)).lam i (MonoidAlgebra.single g 1) ∈ K) ∧
      ∀ v i g, ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) ∈ K := by
  choose P hP using hf
  have hψ : ∀ v i g, ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) =
      ∑ b, (∑ a, (P v).val i a * mat ρ (F.φ v g) a b) * (P v).inv b i := fun v i g => by
    rw [← (hP v g).2 i]
    simp only [Units.val_mul, Matrix.mul_apply]
    rfl
  haveI : CompactSpace F.G₀ := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ F.η_open).isCompact
  obtain ⟨K₁, h₁, hK₁⟩ := GlobalTheory.CompactRepField.exists_finiteDimensional_entries_mem l F.G₀ n ρ hρ
  obtain ⟨K₂, h₂, hK₂⟩ := qb_fd fun x : F.Vl × Fin n × Fin n => (P x.1).val x.2.1 x.2.2
  obtain ⟨K₃, h₃, hK₃⟩ := qb_fd fun x : F.Vl × Fin n × Fin n => (P x.1).inv x.2.1 x.2.2
  refine ⟨fun v i => ?_, K₁ ⊔ (K₂ ⊔ K₃), inferInstance, fun i g => ?_, fun v i g => ?_⟩
  · simp only [hψ]
    exact continuous_finset_sum _ fun b _ => (continuous_finset_sum _ fun a _ =>
      continuous_const.mul ((hρ a b).comp (F.φ_cont v))).mul continuous_const
  · refine (le_sup_left : K₁ ≤ _) ?_
    let M : Matrix (Fin n) (Fin n) K₁ := Matrix.of fun a b => ⟨_, hK₁ g a b⟩
    have hM : mat ρ g = M.map (algebraMap K₁ (PadicAlgCl l)) := rfl
    rw [GDet.lam, (UpperTheory.V.AlgebraTools.Det.repApi (mat ρ)).2.1, hM, Matrix.charpoly_map, Polynomial.coeff_map]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (SetLike.coe_mem _)
  · rw [hψ]
    exact sum_mem fun b _ => mul_mem (sum_mem fun a _ => mul_mem
      ((le_sup_left.trans le_sup_right : K₂ ≤ _) (hK₂ (v, i, a))) ((le_sup_left : K₁ ≤ _) (hK₁ _ a b)))
      ((le_sup_right.trans le_sup_right : K₃ ≤ _) (hK₃ (v, b, i)))
private theorem qb_tr {n : ℕ} {A L G : Type} [CommRing A] [CommRing L] [Group G] (hn : 0 < n) (j : A →+* L)
    (hj : Function.Injective j) (D : GDet n A G) (ρ : G →* Matrix (Fin n) (Fin n) L) (hD : D.map j = GDet.ofRep ρ)
    (x y : MonoidAlgebra A G) (hy : GDet.repAlg ρ L (MonoidAlgebra.mapRingHom G j y) = 0) : D.tr (x * y) = 0 := by
  apply hj
  rw [GDet.tr, ← ((UpperTheory.V.CA.d_gmap D).2.2.1 j _).2, hD, map_zero, ← GDet.tr,
    (UpperTheory.V.AlgebraTools.Det.repApi ρ).2.2.1 hn, map_mul, map_mul, hy, mul_zero, Matrix.trace_zero]
private theorem qb_pair {l : ℕ} [Fact l.Prime] {F : GFrame l} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
    [Algebra O (PadicAlgCl l)] {n : ℕ} (r : Resid F O n) (B : UniversalOrdinaryDeterminantRing r)
    (ρ : F.G₀ →* GL (Fin n) (PadicAlgCl l)) (ψ : ∀ v, Fin n → F.Gv v →* (PadicAlgCl l)ˣ)
    (hρ : ∀ a b, Continuous fun g => mat ρ g a b)
    (hψ : ∀ v i, Continuous fun g => ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l))
    (P : GL (Fin n) (PadicAlgCl l)) (hP : F.IsForm O n ρ P)
    (h1 : ∀ i g (c : O), residue O c = r.Dbar.lam i (MonoidAlgebra.single g 1) →
      ‖(GDet.ofRep (mat ρ)).lam i (MonoidAlgebra.single g 1) - algebraMap O _ c‖ < 1)
    (h2 : ∀ u, ∀ g ∈ r.Ip u, ρ g = 1)
    (h3 : ∀ v i g (c : O), residue O c = r.psib v i g →
      ‖((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) - algebraMap O _ c‖ < 1)
    (h4 : ∀ v i (g : F.mu v), ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) = algebraMap O _ (r.th v i g : O))
    (h5 : ∀ v, HasFlag (ρ.comp (F.φ v)) (ψ v))
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (A : Subalgebra O (PadicAlgCl l)) [IsCO O A]
    (hA : ∀ x, x ∈ A ↔ x ∈ K ∧ ∃ c : O, ‖x - algebraMap O _ c‖ < 1)
    (hm : ∀ a : A, a ∈ maximalIdeal A ↔ ‖(a : PadicAlgCl l)‖ < 1)
    (k1 : ∀ i g, (GDet.ofRep (mat ρ)).lam i (MonoidAlgebra.single g 1) ∈ K)
    (k2 : ∀ v i g, ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) ∈ K) :
    ∃ p : Pair r A, p.Maps (A.val : A →+* PadicAlgCl l) (GDet.ofRep (mat ρ)) ψ := by
  have hj : Function.Injective (A.val : A →+* PadicAlgCl l) := Subtype.val_injective
  obtain ⟨D, hD, -⟩ := groupDeterminant_existsUnique_descent_of_injective n A (PadicAlgCl l) F.G₀ _ hj (GDet.ofRep (mat ρ)) fun i g => by
    obtain ⟨c, hc⟩ := residue_surjective (r.Dbar.lam i (MonoidAlgebra.single g 1))
    exact ⟨⟨_, (hA _).2 ⟨k1 i g, c, h1 i g c hc⟩⟩, rfl⟩
  have hψA : ∀ v i g, ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) ∈ A := fun v i g => by
    obtain ⟨c, hc⟩ := residue_surjective (r.psib v i g : ResidueField O)
    exact (hA _).2 ⟨k2 v i g, c, h3 v i g c hc⟩
  let ψ' : ∀ v, Fin n → F.Gv v →* Aˣ := fun v i => MonoidHom.toHomUnits
    { toFun := fun g => ⟨ψ v i g, hψA v i g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g h => Subtype.ext (by simp) }
  have hψ' : ∀ v i g, ((ψ' v i g : A) : PadicAlgCl l) = ψ v i g := fun _ _ _ => rfl
  have hmap : ∀ i y, (GDet.ofRep (mat ρ)).lam i (MonoidAlgebra.mapRingHom F.G₀ (A.val : A →+* PadicAlgCl l) y) =
      (D.lam i y : A) := fun i y => by
    rw [← hD]
    exact ((UpperTheory.V.CA.d_gmap D).2.2.1 _ y).2 i
  have hlam : ∀ i g, (GDet.ofRep (mat ρ)).lam i (MonoidAlgebra.single g 1) = (D.lam i (MonoidAlgebra.single g 1) : A) :=
    fun i g => by rw [← hmap, MonoidAlgebra.mapRingHom_single, map_one]
  have hn : ∀ y, B.u.D.tr y = 0 → 0 < n := fun y hy => by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have h0 := (UpperTheory.V.AlgebraTools.Det.chiApi B.u.D y).1
      simp only [GDet.tr, GDet.lam, Nat.zero_sub, pow_zero, one_mul, pow_one] at h0 hy
      simp [h0] at hy
    · exact h
  refine ⟨⟨D, ψ', fun i => ?_, ?_, fun v i => ⟨?_, fun g => ?_, fun g => Subtype.ext (h4 v i g)⟩, fun i g => ?_,
    fun v g h => ?_, fun u g hg h => ?_⟩, hD, fun v i => MonoidHom.ext fun g => Units.ext rfl⟩
  · refine qb_adic K A hA hm _ ?_
    simp only [← hlam]
    exact UpperTheory.V.AlgebraTools.Det.repCont (mat ρ) (continuous_matrix hρ) i
  · refine UpperTheory.V.CA.d_gext _ _ fun g i _ _ => ?_
    have h := ((UpperTheory.V.CA.d_gmap D).2.2.1 (res O A : A →+* ResidueField O) (MonoidAlgebra.single g 1)).2 i
    rw [MonoidAlgebra.mapRingHom_single, map_one] at h
    rw [h]
    exact qb_res A hm _ _ fun c hc => hlam i g ▸ h1 i g c hc
  · exact qb_adic K A hA hm _ (hψ v i)
  · exact qb_res A hm _ _ (h3 v i g)
  · apply Subtype.ext
    rw [← hmap, ← (UpperTheory.V.AlgebraTools.Det.starApi F O A n).2.2.2.2.2 _ A.val, ← hlam, MonoidAlgebra.mapRingHom_single, map_one]
    exact (UpperTheory.V.AlgebraTools.Det.polarIffLam F O _ n _).1 (UpperTheory.V.AlgebraTools.Det.formRep F O _ n ρ P hP).2.2 i g
  · refine qb_tr (hn _ (B.u.Ord v g h)) _ hj D _ hD _ _ ?_
    rw [← UpperTheory.V.AlgebraTools.Det.oElRep F O _ n ρ v (ψ v) (h5 v) g]
    congr 1
    simp only [GFrame.oEl, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    simp only [Function.comp_apply, map_sub, MonoidAlgebra.mapRingHom_single, map_one]
    rfl
  · refine qb_tr (hn _ (B.u.I u g hg h)) _ hj D _ hD _ _ ?_
    rw [map_sub, map_sub, map_one, map_one, MonoidAlgebra.mapRingHom_single, map_one, sub_eq_zero]
    simp [GDet.repAlg, mat, h2 u g hg]
end

set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W
namespace UpperTheory.V.W
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [Finite (ResidueField O)] [CharP (ResidueField O) l]
      [Algebra O (PadicAlgCl l)] [IsScalarTower ℤ_[l] O (PadicAlgCl l)] [FaithfulSMul O (PadicAlgCl l)] (n : ℕ) (r : Resid F O n) (B : UniversalOrdinaryDeterminantRing r)
      (ρ : F.G₀ →* GL (Fin n) (PadicAlgCl l)) (ψ : ∀ v, Fin n → F.Gv v →* (PadicAlgCl l)ˣ), (∀ a b, Continuous fun g => mat ρ g a b) →
      (∃ P : GL (Fin n) (PadicAlgCl l), F.IsForm O n ρ P) →
      (∀ i g (c : O), residue O c = r.Dbar.lam i (MonoidAlgebra.single g 1) → ‖(GDet.ofRep (mat ρ)).lam i (MonoidAlgebra.single g 1) - algebraMap O _ c‖ < 1) →
      (∀ u, ∀ g ∈ r.Ip u, ρ g = 1) → (∀ v i g (c : O), residue O c = r.psib v i g → ‖((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) - algebraMap O _ c‖ < 1) →
      (∀ v i (g : F.mu v), ((ψ v i g : (PadicAlgCl l)ˣ) : PadicAlgCl l) = algebraMap O _ (r.th v i g : O)) → (∀ v, HasFlag (ρ.comp (F.φ v)) (ψ v)) →
      ∃! f : B.B →ₐ[O] PadicAlgCl l, B.u.Maps (f : B.B →+* PadicAlgCl l) (GDet.ofRep (mat ρ)) ψ := by
  intro l _ F O _ _ _ _ _ _ _ _ _ _ _ n r B ρ ψ hρ ⟨P, hP⟩ h1 h2 h3 h4 h5
  obtain ⟨hψ, K₁, f₁, k1, k2⟩ := qb_field F ρ ψ hρ h5
  obtain ⟨K₀, f₀, k0⟩ := qb_fdmod (IsScalarTower.toAlgHom ℤ_[l] O (PadicAlgCl l)).toLinearMap
  have main : ∀ K : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] K →
      ∃ f : B.B →ₐ[O] PadicAlgCl l, B.u.Maps (f : B.B →+* PadicAlgCl l) (GDet.ofRep (mat ρ)) ψ ∧
        ∀ f' : B.B →ₐ[O] PadicAlgCl l, (∀ x, f' x ∈ K) →
          B.u.Maps (f' : B.B →+* PadicAlgCl l) (GDet.ofRep (mat ρ)) ψ → f' = f := by
    intro K _
    obtain ⟨A, _, hA, hm⟩ := qb_ring (O := O) (K ⊔ (K₀ ⊔ K₁)) fun c =>
      (le_sup_left.trans le_sup_right : K₀ ≤ _) (k0 c)
    obtain ⟨p, hD, hp⟩ := qb_pair r B ρ ψ hρ hψ P hP h1 h2 h3 h4 h5 _ A hA hm
      (fun i g => (le_sup_right.trans le_sup_right : K₁ ≤ _) (k1 i g))
      (fun v i g => (le_sup_right.trans le_sup_right : K₁ ≤ _) (k2 v i g))
    obtain ⟨f, ⟨hf1, hf2⟩, hu⟩ := B.univ A p
    refine ⟨A.val.comp f, ⟨?_, fun v i => ?_⟩, fun f' hK ⟨hf1', hf2'⟩ => ?_⟩
    · rw [← hD, ← hf1, (UpperTheory.V.CA.d_gmap B.u.D).2.1]
      rfl
    · rw [← hp, ← hf2]
      rfl
    · letI : Algebra ℤ_[l] B.B := ((algebraMap O B.B).comp (algebraMap ℤ_[l] O)).toAlgebra
      haveI : IsScalarTower ℤ_[l] O B.B := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hmem : ∀ x, f' x ∈ A := fun x => by
        obtain ⟨c, hc⟩ := IsCO.res_surj (O := O) x
        refine (hA _).2 ⟨(le_sup_left : K ≤ _) (hK x), c, ?_⟩
        simpa using qb_norm_lt (f'.restrictScalars ℤ_[l]) _ hc
      rw [← hu (f'.codRestrict A hmem) ⟨?_, fun v i => ?_⟩]
      · rfl
      · refine (groupDeterminant_existsUnique_descent_of_injective n A (PadicAlgCl l) F.G₀ (A.val : A →+* PadicAlgCl l) Subtype.val_injective
          (GDet.ofRep (mat ρ)) fun i g => ?_).unique ?_ hD
        · have h := ((UpperTheory.V.CA.d_gmap p.D).2.2.1 (A.val : A →+* PadicAlgCl l) (MonoidAlgebra.single g 1)).2 i
          rw [MonoidAlgebra.mapRingHom_single, map_one, hD] at h
          exact ⟨_, h.symm⟩
        · rw [(UpperTheory.V.CA.d_gmap B.u.D).2.1]
          exact hf1'
      · refine MonoidHom.ext fun g => Units.ext (Subtype.ext ?_)
        exact congrArg Units.val (DFunLike.congr_fun ((hf2' v i).trans (hp v i).symm) g)
  haveI : Algebra.IsAlgebraic ℤ_[l] (PadicAlgCl l) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := ℚ_[l])).2 inferInstance
  have hinj : Function.Injective (algebraMap ℤ_[l] O) := by
    refine Function.Injective.of_comp (f := algebraMap O (PadicAlgCl l)) fun a b h => ?_
    simp only [Function.comp_apply, ← IsScalarTower.algebraMap_apply] at h
    simp only [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (PadicAlgCl l)] at h
    exact IsFractionRing.injective ℤ_[l] ℚ_[l] ((algebraMap ℚ_[l] (PadicAlgCl l)).injective h)
  haveI : Algebra.IsAlgebraic O (PadicAlgCl l) := Algebra.IsAlgebraic.extendScalars hinj
  have fin : ∀ f : B.B →ₐ[O] PadicAlgCl l,
      ∃ K : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] K ∧ ∀ x, f x ∈ K := fun f => by
    haveI := exists_algebraicPoint_of_groupDeterminant O B.B (PadicAlgCl l) f
    haveI : Module.Finite ℤ_[l] f.range := Module.Finite.trans O f.range
    obtain ⟨K, hK, h⟩ := qb_fdmod (f.range.val.toLinearMap.restrictScalars ℤ_[l])
    exact ⟨K, hK, fun x => h ⟨f x, x, rfl⟩⟩
  obtain ⟨f, hf, -⟩ := main ⊥ inferInstance
  refine ⟨f, hf, fun f' hf' => ?_⟩
  obtain ⟨K, _, hK⟩ := fin f
  obtain ⟨K', _, hK'⟩ := fin f'
  obtain ⟨f'', -, hu⟩ := main (K ⊔ K') inferInstance
  rw [hu f (fun x => (le_sup_left : K ≤ _) (hK x)) hf, hu f' (fun x => (le_sup_right : K' ≤ _) (hK' x)) hf']
end UpperTheory.V.W
