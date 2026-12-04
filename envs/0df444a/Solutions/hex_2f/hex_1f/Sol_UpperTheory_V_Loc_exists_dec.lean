-- Prove2me | solution 1 for UpperTheory.V.Loc.exists_dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:13.008664+00:00
-- url     : https://prove2.me/submissions/96e6050f-721c-4016-aa47-ea27b3a663d3

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupEquivLocalGaloisGroup
import Definitions.hex_6a.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateFin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ea.hex_90.Thm_GlobalTheory_DecLocal_exists_place_below
import Theorems.hex_40.hex_fe.Thm_GlobalTheory_DecLocal_finrank_closure_eq_locDeg
import Theorems.hex_ce.hex_d1.Thm_GlobalTheory_DecLocal_norm_lt_one_iff
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_46.hex_52.Thm_GlobalTheory_PlaceBridge_exists_mulEquiv
import Theorems.hex_9f.hex_70.Thm_GlobalTheory_PlaceBridge_finiteDimensional_adjoin_range
import Theorems.hex_ff.hex_59.Thm_GlobalTheory_PlaceBridge_mem_GK_iff
import Theorems.hex_b0.hex_6a.Thm_GlobalTheory_PlaceBridge_norm_l_lt_one
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_14.hex_02.Thm_ReciprocityTheory_PGsh_exists_primitiveRoot
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual
private theorem exists_field {v : ℕ} [Fact v.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    {A : ValuationSubring Ω} {j : Ω →+* PadicAlgCl v} (hA : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1)
    (U : Subgroup (GQ v)) (hU : IsOpen (U : Set (GQ v))) :
    ∃ F : IntermediateField ℚ Ω, FiniteDimensional ℚ F ∧
      ∀ τ : GQ v, τ ∈ U ↔ ∀ x : F, τ (j (algebraMap F Ω x)) = j (algebraMap F Ω x) := by
  let K0 : FinExt v := ⟨IntermediateField.adjoin ℚ_[v] (Set.range fun x : ℚ => j (algebraMap ℚ Ω x)),
    GlobalTheory.PlaceBridge.finiteDimensional_adjoin_range (j.comp (algebraMap ℚ Ω))⟩
  obtain ⟨e, he, he', hec⟩ := GlobalTheory.PlaceBridge.exists_mulEquiv (E := ℚ) hA K0 rfl
  have hall : ∀ τ : GQ v, τ ∈ GK K0 := fun τ =>
    (GlobalTheory.PlaceBridge.mem_GK_iff (j := j) K0 rfl τ).2 fun x => by simp
  let ψ : ↥(Dec (F := ℚ) A) →* GQ v := (GK K0).subtype.comp e.toMonoidHom
  have hψ : Continuous ψ := continuous_subtype_val.comp he
  obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 (hU.preimage hψ)
  have hW1 : (1 : Ω ≃ₐ[ℚ] Ω) ∈ W := by
    have : (1 : ↥(Dec (F := ℚ) A)) ∈ ψ ⁻¹' (U : Set (GQ v)) := by
      show ψ 1 ∈ U
      rw [map_one]; exact U.one_mem
    rw [← hWe] at this
    exact this
  haveI : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW hW1
  let H : Subgroup (Ω ≃ₐ[ℚ] Ω) := (U.comap ψ).map (Dec (F := ℚ) A).subtype ⊔ N.toSubgroup
  have hHo : IsOpen (H : Set (Ω ≃ₐ[ℚ] Ω)) := Subgroup.isOpen_mono le_sup_right N.isOpen
  have hHc : IsClosed (H : Set (Ω ≃ₐ[ℚ] Ω)) := H.isClosed_of_isOpen hHo
  have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩
  have hmem : ∀ g : ↥(Dec (F := ℚ) A), (g : Ω ≃ₐ[ℚ] Ω) ∈ H ↔ ψ g ∈ U := fun g => by
    refine ⟨fun hg => ?_, fun hg => Subgroup.mem_sup_left ⟨g, hg, rfl⟩⟩
    have hg' : (g : Ω ≃ₐ[ℚ] Ω) ∈ (H : Set (Ω ≃ₐ[ℚ] Ω)) := hg
    rw [Subgroup.mul_normal] at hg'
    obtain ⟨_, ⟨u, hu, rfl⟩, n, hn, hun⟩ := hg'
    have h1 : u⁻¹ * g ∈ ψ ⁻¹' (U : Set (GQ v)) := by
      rw [← hWe]
      apply hN
      have : ((u⁻¹ * g : ↥(Dec (F := ℚ) A)) : Ω ≃ₐ[ℚ] Ω) = n := by
        rw [Subgroup.coe_mul, ← hun]; simp
      show ((u⁻¹ * g : ↥(Dec (F := ℚ) A)) : Ω ≃ₐ[ℚ] Ω) ∈ N
      rw [this]; exact hn
    have h2 := U.mul_mem (show ψ u ∈ U from hu) (show ψ (u⁻¹ * g) ∈ U from h1)
    rwa [← map_mul, mul_inv_cancel_left] at h2
  refine ⟨IntermediateField.fixedField H, ?_, fun τ => ?_⟩
  · rw [← InfiniteGalois.isOpen_iff_finite, hfix]; exact hHo
  · obtain ⟨g, hg⟩ := e.surjective ⟨τ, hall τ⟩
    have hτ : ψ g = τ := congrArg Subtype.val hg
    have hc : ∀ x, τ (j x) = j ((g : Ω ≃ₐ[ℚ] Ω) x) := fun x => by rw [← hτ]; exact hec g x
    rw [← hτ, ← hmem, hτ]
    conv_lhs => rw [← hfix]
    rw [IntermediateField.mem_fixingSubgroup_iff]
    simp only [hc, j.injective.eq_iff]
    exact ⟨fun h x => h x x.2, fun h x hx => h ⟨x, hx⟩⟩
section Transport
variable {R R' Γ Γ' M : Type} [CommRing R] [CommRing R'] [Group Γ] [TopologicalSpace Γ] [Group Γ']
  [TopologicalSpace Γ'] [AddCommGroup M] [Module R M] [Module R' M] [TopologicalSpace M] [DiscreteTopology M]
  (ρ : Representation R Γ M) (ρ' : Representation R' Γ' M) (e : Γ' ≃* Γ) (he : Continuous e)
  (he' : Continuous e.symm) (h : ∀ g m, ρ' g m = ρ (e g) m)
end Transport
end

set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual
namespace UpperTheory.V.Loc
theorem _root_.solution {v : ℕ} [Fact v.Prime] {G : Type} [Group G] [TopologicalSpace G]
    (φ : G →* GQ v) (hφ : IsOpenEmbedding φ) (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] :
    ∃ (F : IntermediateField ℚ Ω) (_ : NumberField F) (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 F))
      (e : ↥(Dec (F := F) A) ≃* G), IsPlaceOver A w ∧ ((v : ℕ) : 𝓞 F) ∈ w.asIdeal ∧ Continuous e ∧
      Continuous e.symm ∧ locDeg w = φ.range.index ∧ ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (g : ↥(Dec (F := F) A)),
        PadicInt.toZModPow r ((cyc v l (φ (e g)) : ℤ_[l]ˣ) : ℤ_[l]) =
          (cycMod F Ω l r (g : Ω ≃ₐ[F] Ω) : ZMod (l ^ r)) := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : Algebra.IsAlgebraic ℚ Ω := IsAlgClosure.isAlgebraic
  let j0 : Ω →ₐ[ℚ] PadicAlgCl v := IsAlgClosed.lift
  let j : Ω →+* PadicAlgCl v := j0.toRingHom
  let A : ValuationSubring Ω := (Valued.v (R := PadicAlgCl v)).valuationSubring.comap j
  have hA : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1 := fun x => by
    change Valued.v (j x) ≤ 1 ↔ _
    rw [PadicAlgCl.valuation_def]
    exact Iff.rfl
  obtain ⟨F, hF, hFU⟩ := exists_field hA φ.range (by simpa using hφ.isOpen_range)
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := by convert hF <;> exact Subsingleton.elim _ _ }
  haveI : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  let K : FinExt v := ⟨IntermediateField.adjoin ℚ_[v] (Set.range fun x : F => j (algebraMap F Ω x)),
    GlobalTheory.PlaceBridge.finiteDimensional_adjoin_range (j.comp (algebraMap F Ω))⟩
  obtain ⟨e, he, he', hec⟩ := GlobalTheory.PlaceBridge.exists_mulEquiv (E := F) hA K rfl
  have hK : GK K = φ.range := Subgroup.ext fun τ =>
    (GlobalTheory.PlaceBridge.mem_GK_iff (j := j) K rfl τ).trans (hFU τ).symm
  obtain ⟨w, hw, hAw⟩ := GlobalTheory.DecLocal.exists_place_below (p := v) (F := F) A
    ((GlobalTheory.DecLocal.norm_lt_one_iff A j hA _).1 (by simpa using GlobalTheory.PlaceBridge.norm_l_lt_one (l := v)))
  let e' : ↥(Dec (F := F) A) ≃* G :=
    (e.trans (MulEquiv.subgroupCongr hK)).trans (MonoidHom.ofInjective hφ.injective).symm
  have he1 : ∀ g, φ (e' g) = (e g : GQ v) := fun g => MonoidHom.apply_ofInjective_symm hφ.injective _
  refine ⟨F, inferInstance, A, w, e', hAw, hw, ?_, ?_, ?_, fun l _ r g => ?_⟩
  · rw [hφ.isInducing.continuous_iff]
    have : φ ∘ e' = fun g => (e g : GQ v) := funext he1
    rw [this]
    exact continuous_subtype_val.comp he
  · have : (e'.symm : G → _) = fun g => e.symm ⟨φ g, hK ▸ ⟨g, rfl⟩⟩ := rfl
    rw [this]
    exact he'.comp (hφ.continuous.subtype_mk _)
  · rw [← GlobalTheory.DecLocal.finrank_closure_eq_locDeg v F Ω A j hA w hAw, ← hK]
    exact IntermediateField.finrank_eq_fixingSubgroup_index _ _
  · have hl : l.Prime := Fact.out
    have : NeZero ((l : ℕ) : Ω) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
    have : NeZero ((l : ℕ) : Om v) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
    have : NeZero (l ^ r) := ⟨pow_ne_zero _ hl.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ r)
    have hζ' := hζ.map_of_injective j.injective
    have ha : (g : Ω ≃ₐ[F] Ω) ζ = ζ ^ ((cycMod F Ω l r (g : Ω ≃ₐ[F] Ω) : ZMod (l ^ r))).val :=
      cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (Ω ≃ₐ[F] Ω) Ω (g : Ω ≃ₐ[F] Ω)) ζ
        hζ.pow_eq_one
    have hb : (φ (e' g)) (j ζ) = j ζ ^ (PadicInt.toZModPow r ((cyc v l (φ (e' g)) : ℤ_[l]ˣ) : ℤ_[l])).val :=
      cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (GQ v) (Om v) (φ (e' g))) _
        hζ'.pow_eq_one
    have hc : (φ (e' g)) (j ζ) = j ((g : Ω ≃ₐ[F] Ω) ζ) := by rw [he1]; exact hec g ζ
    rw [hc, ha, map_pow] at hb
    exact (ZMod.val_injective _ (hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hb)).symm
end UpperTheory.V.Loc
