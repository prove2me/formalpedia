-- Prove2me | Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:49:14.810552+00:00
-- url     : https://prove2.me/theorems/708bb545-f0b4-5ae4-8fb3-3ea78c767516
-- title:
--   Good Tuple Condition Of Idempotent Zero
-- statement:
--   Definitions and structural lemmas for Good Tuple Condition Of Idempotent Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodTupleConditionOfIdempotentZero.lean

import Mathlib
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_42.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingHomOfIsIntegral
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_81.hex_01.Thm_Formalism_FrobeniusOrbits_SplitK_bK_sq
import Theorems.hex_c8.hex_15.Thm_Formalism_FrobeniusOrbits_SplitK_clause
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_0c.hex_a4.Thm_Formalism_HC_HostRaw_finrank_K
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e7.hex_d0.Thm_GlobalTheory_HostSplit_jacobiSym_neg_eq_one
import Theorems.hex_ba.hex_5c.Thm_GlobalTheory_HostSplit_ncard_placesOver
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_f4.hex_fd.Thm_GlobalTheory_RingHomOfIsIntegral_nonempty_ringHom
import Theorems.hex_ce.hex_ca.Thm_GlobalTheory_WittFracComplex_nonempty_ringHom_complex
import Theorems.hex_c1.hex_90.Thm_GlobalTheory_discr_eq_neg_of_sq_eq
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_74.hex_03.Thm_ReciprocityTheory_Gal_continuous_cycZ
import Theorems.hex_52.hex_43.Thm_ReciprocityTheory_Gal_cycZ_toZModPow_eq
import Theorems.hex_d6.hex_31.Thm_ReciprocityTheory_Gal_isPlaceOver_placeOf
import Theorems.hex_5d.hex_8e.Thm_ReciprocityTheory_Gal_unramOutside_iff
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.GaloisStage
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open scoped Pointwise
theorem finite_placesOver (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : p ≠ 0) :
    (placesOver E p).Finite := by
  have h : Ideal.span {((p : ℕ) : 𝓞 E)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  refine (Ideal.finite_factors h).subset fun v hv => ?_
  exact Ideal.dvd_span_singleton.2 hv
theorem nonempty_lData (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (l : ℕ) [hl : Fact l.Prime] : Nonempty (Formalism.GaloisCohomology.LData F Ω l) := by
  have hfin := finite_placesOver F hl.out.ne_zero
  have hun : UnramOutside (hfin.toFinset : Set (HeightOneSpectrum (𝓞 F))) (cycZ F Ω l) := by
    rw [unramOutside_iff _ _ (continuous_cycZ F Ω l)]
    intro v hv A hA σ hσ
    have hv' : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal := by simpa [placesOver] using hv
    refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)
    rw [cycZ_toZModPow_eq hv' hA (q := 1) (fun x hx => by simpa using hσ.2 x hx) n]
    simp
  exact ⟨⟨hfin.toFinset, hfin.coe_toFinset, fun v => placeOf Ω v.1, fun v => isPlaceOver_placeOf Ω v.1,
    QuotientGroup.lift _ (cycZ F Ω l) hun, MonoidHom.ext fun _ => rfl⟩⟩
theorem isAlgebraic_rat (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    [CharZero Ω] : Algebra.IsAlgebraic ℚ Ω :=
  Algebra.IsAlgebraic.trans ℚ F Ω
variable {R : Ranks}
set_option synthInstance.maxHeartbeats 400000 in

theorem exists_isCMConjOm (H : Host R) (Ω : Type) [Field Ω] [Algebra H.E Ω] [IsAlgClosure H.E Ω] :
    ∃ c : Ω ≃+* Ω, IsCMConjOm H.E Ω c := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap H.E Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed H.E
  have : Algebra.IsAlgebraic ℚ Ω := isAlgebraic_rat H.E Ω
  have : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ Ω := {}
  let j : Ω →+* ℂ := (IsAlgClosed.lift : Ω →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) j
    ((starRingEnd ℂ).comp j) (Subsingleton.elim _ _)
  have h : ∀ x, j (σ.symm x) = starRingEnd ℂ (j x) := fun x => RingHom.congr_fun hσ x
  refine ⟨σ.symm.toRingEquiv, ⟨j, h⟩, fun x => ⟨H.conj x, j.injective ?_⟩⟩
  exact (h _).trans (H.conjE_apply (j.comp (algebraMap H.E Ω)) x).symm
theorem finrank_K (H : Host R) : Module.finrank ℚ H.K = 2 :=
  Formalism.FrobeniusOrbits.SplitK.finrank_K H.hyp.2.1.pos (H.sqd_sq)
theorem discr_K (H : Host R) : NumberField.discr H.K = -(H.d : ℤ) :=
  discr_eq_neg_of_sq_eq (finrank_K H) H.hyp.2.1.squarefree (by have := H.hyp.2.2.2.1; omega)
    (Formalism.FrobeniusOrbits.SplitK.bK_sq (H.sqd_sq))
theorem split_K (H : Host R) {p : ℕ} (hp : p.Prime) (hc : p % (H.QS * H.q * H.d) = 1) :
    (placesOver H.K p).ncard = Module.finrank ℚ H.K := by
  have hd16 : H.d % 16 = 7 := H.hyp.2.2.2.1
  have hmod : ∀ m : ℕ, 1 < m → m ∣ H.QS * H.q * H.d → p % m = 1 := by
    intro m hm hdv
    rw [← Nat.mod_mod_of_dvd p hdv, hc]
    exact Nat.mod_eq_of_lt hm
  have h4 : p % 4 = 1 := hmod 4 (by norm_num)
    ((((pow_dvd_pow 2 (Nat.le_add_left 2 R.e)).trans H.tower_dvd).mul_right _).mul_right _)
  have hd : p % H.d = 1 := hmod _ (by omega) (dvd_mul_left _ _)
  rw [finrank_K, GlobalTheory.HostSplit.ncard_placesOver H.K hp]
  exact (Formalism.FrobeniusOrbits.SplitK.clause H.hyp.2.1 (by omega) (H.sqd_sq) p hp).2
    (Or.inr ⟨by omega, GlobalTheory.HostSplit.jacobiSym_neg_eq_one (by omega) h4 hd⟩)
theorem exists_teichC (g : ℕ) [Fact g.Prime] : ∃ t : Formalism.CyclotomicNorms.Fbar g →* ℂ,
    ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y := by
  obtain ⟨j⟩ := GlobalTheory.WittFracComplex.nonempty_ringHom_complex g
  let W := WittVector g (AlgebraicClosure (ZMod g))
  let i : W →+* FractionRing W := algebraMap W (FractionRing W)
  have j' : FractionRing W →+* ℂ := j
  refine ⟨(j'.comp i).toMonoidHom.comp (WittVector.teichmuller g), fun x y _ _ h => ?_⟩
  have h1 : j' (i (WittVector.teichmuller g x)) = j' (i (WittVector.teichmuller g y)) := h
  have h2 := IsFractionRing.injective W (FractionRing W) (j'.injective h1)
  have h3 := congrArg (fun w : W => w.coeff 0) h2
  simpa using h3
theorem isOfFinOrder_fbar (g : ℕ) [Fact g.Prime] {x : Formalism.CyclotomicNorms.Fbar g} (hx : x ≠ 0) : IsOfFinOrder x := by
  have hint : IsIntegral (ZMod g) x := Algebra.IsIntegral.isIntegral x
  have := IntermediateField.adjoin.finiteDimensional hint
  have : Finite (IntermediateField.adjoin (ZMod g) {x}) := Module.finite_of_finite (ZMod g)
  let y : IntermediateField.adjoin (ZMod g) {x} := ⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have h1 : IsOfFinOrder (Units.mk0 y hy) := isOfFinOrder_of_finite _
  exact ((IntermediateField.adjoin (ZMod g) {x}).val.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder h1
theorem nonempty_reduction (l : ℕ) [hl : Fact l.Prime] :
    Nonempty (integralClosure ℤ ℂ →+* Formalism.CyclotomicNorms.Fbar l) :=
  _root_.GlobalTheory.RingHomOfIsIntegral.nonempty_ringHom l
theorem exists_iota (g l : ℕ) [Fact g.Prime] [hl : Fact l.Prime] : ∃ ι : Formalism.CyclotomicNorms.Fbar g →* Formalism.CyclotomicNorms.Fbar l,
    ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → (orderOf x).Coprime l → (orderOf y).Coprime l →
      ι x = ι y → x = y := by
  obtain ⟨t, ht⟩ := exists_teichC g
  obtain ⟨ρ⟩ := nonempty_reduction l
  have hint : ∀ x, t x ∈ integralClosure ℤ ℂ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h : t 0 * t 0 = t 0 := by rw [← map_mul, mul_zero]
      rcases eq_or_ne (t 0) 0 with h0 | h0
      · rw [h0]; exact zero_mem _
      · rw [(mul_eq_left₀ h0).1 h]; exact one_mem _
    · refine IsIntegral.of_pow (isOfFinOrder_fbar g hx).orderOf_pos ?_
      rw [← map_pow, pow_orderOf_eq_one, map_one]
      exact isIntegral_one
  let t' : Formalism.CyclotomicNorms.Fbar g →* integralClosure ℤ ℂ := t.codRestrict (integralClosure ℤ ℂ) hint
  refine ⟨ρ.toMonoidHom.comp t', fun x y hx hy cx cy h => ?_⟩
  have hz : x * y⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hy)
  set n := orderOf (x * y⁻¹) with hn
  have hnpos : 0 < n := (isOfFinOrder_fbar g hz).orderOf_pos
  have hcop : n.Coprime l := by
    refine Nat.Coprime.coprime_dvd_left ?_ (Nat.Coprime.mul_left cx cy)
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [mul_pow, inv_pow, pow_mul, pow_orderOf_eq_one, mul_comm (orderOf x), pow_mul, pow_orderOf_eq_one]
    simp
  have hprim : IsPrimitiveRoot (t' (x * y⁻¹)) n := by
    refine ⟨by rw [← map_pow, hn, pow_orderOf_eq_one, map_one], fun m hm => orderOf_dvd_of_pow_eq_one ?_⟩
    refine ht _ _ (pow_ne_zero _ hz) one_ne_zero ?_
    rw [map_pow, map_one]
    exact congrArg Subtype.val hm
  have : NeZero ((n : ℕ) : Formalism.CyclotomicNorms.Fbar l) := ⟨fun h0 =>
    (Nat.Prime.coprime_iff_not_dvd hl.out).1 hcop.symm ((CharP.cast_eq_zero_iff _ l n).1 h0)⟩
  have h1 : ρ (t' (x * y⁻¹)) = 1 := by
    have h2 : ρ (t' x) = ρ (t' y) := h
    rw [map_mul, map_mul, h2, ← map_mul, ← map_mul, mul_inv_cancel₀ hy, map_one, map_one]
  have h3 : IsPrimitiveRoot (1 : Formalism.CyclotomicNorms.Fbar l) n := by
    rw [← isRoot_cyclotomic_iff, ← h1, ← map_cyclotomic n ρ]
    exact (hprim.isRoot_cyclotomic hnpos).map
  have h4 : n = 1 := h3.unique IsPrimitiveRoot.one
  exact (mul_inv_eq_one₀ hy).1 (orderOf_eq_one_iff.1 h4)
section Records
variable {H : Host R} {what₂ : Rows.Data R}
theorem two_le_r (R : Ranks) : 2 ≤ R.r := by
  have := R.two_le_m
  have := R.m_add_three_le_k
  unfold Ranks.r
  omega
def lData (H : Host R) (p : ℕ) [Fact p.Prime] : Formalism.GaloisCohomology.LData H.E (AlgebraicClosure H.E) p :=
  (nonempty_lData H.E (AlgebraicClosure H.E) p).some
def shaTrue (H : Host R) (p e : ℕ) : ℚ :=
  if hp : p.Prime then haveI : Fact p.Prime := ⟨hp⟩; ((Formalism.GaloisCohomology.shaLen (lData H p) (e : ℤ)).toNat : ℚ) else 0
theorem shaTrue_nonneg (H : Host R) (p e : ℕ) : 0 ≤ shaTrue H p e := by
  unfold shaTrue
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl
theorem monic_unip {K : Type} [CommRing K] [Nontrivial K] (n : ℕ) :
    ((X - 1 : K[X]) ^ n).Monic ∧ ((X - 1 : K[X]) ^ n).natDegree = n := by
  have h : (X - 1 : K[X]).Monic := by simpa using monic_X_sub_C (1 : K)
  have h' : (X - 1 : K[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : K)
  exact ⟨h.pow n, by rw [h.natDegree_pow, h', mul_one]⟩
set_option synthInstance.maxHeartbeats 400000 in

def nData (H : Host R) (what₂ : Rows.Data R) (hsha : ∀ p e, what₂.shaLen p e = shaTrue H p e)
    (hs : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E)
    (hc : what₂.restRowsFiniteGroupCard = ∏ k : Fin 2, (Nat.card (GL (Fin R.r) (ZMod (H.g k)))) ^ R.f) : NData R H what₂ where
  Om := AlgebraicClosure H.E
  plOm := ⟨placeOf _, isPlaceOver_placeOf _⟩
  ldat := lData H
  sha_eq := fun p hp e _ _ n h => by
    rw [hsha, shaTrue, dif_pos hp.out]
    show ((Formalism.GaloisCohomology.shaLen (lData H p) (e : ℤ)).toNat : ℚ) = n
    rw [h, ENat.toNat_natCast]
  Loc := Empty
  locs := fun _ _ => ∅
  locs_mem := fun _ _ i => i.elim
  g_split := hs
  PlG := fun _ => Fin R.f
  card_PlG := fun _ => Fintype.card_fin _
  lab := fun _ _ _ => (X - 1) ^ R.r
  lab_monic := fun k _ _ => haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩; monic_unip _
  chiT := fun _ _ _ => 1
  restN_card_levelGroup_eq := hc
  l := fun i => i.elim
  lPrime := fun i => i.elim
  j := fun i => i.elim
  j_range := fun i => i.elim
  mu := fun i => i.elim
  w := fun i => i.elim
  w_l := fun i => i.elim
  mu_w := fun i => i.elim
  w_tw := fun i => i.elim
  O := fun i => i.elim
  instO := fun i => i.elim
  domO := fun i => i.elim
  dvrO := fun i => i.elim
  algO := fun i => i.elim
  finO := fun i => i.elim
  topO := fun i => i.elim
  trO := fun i => i.elim
  O_adic := fun i => i.elim
  O_complete := fun i => i.elim
  embK := fun i => i.elim
  embK_w := fun i => i.elim
  X := fun i => i.elim
  finX := fun i => i.elim
  neX := fun i => i.elim
  T := fun i => i.elim
  T_local := fun i => i.elim
  T_sep := fun i => i.elim
  Mt := fun i => i.elim
  acgMt := fun i => i.elim
  modMt := fun i => i.elim
  freeMt := fun i => i.elim
  finMt := fun i => i.elim
  act := fun i => i.elim
  act_inj := fun i => i.elim
  prMt := fun i => i.elim
  prMt_span := fun i => i.elim
  prMt_lat := fun i => i.elim
  eig_ne := fun i => i.elim
  chi := fun i => i.elim
  chi_cont := fun i => i.elim
  chi_def := fun i => i.elim
  Z := fun i => i.elim
  Zgood := fun i => i.elim
  s0 := fun i => i.elim
  restNLevelExponent_of_odd := fun i => i.elim
  restNLevelExponent_of_two := fun i => i.elim
  S := fun i => i.elim
  Q := fun i => i.elim
  SQ_split := fun i => i.elim
  SQ_disj := fun i => i.elim
  SQ_l := fun i => i.elim
  S_def := fun i => i.elim
  hT := fun i => i.elim
  T_gen := fun i => i.elim
  gam0 := fun i => i.elim
  locNd_chebotarevPlace_mem := fun i => i.elim
  restN_tameGenerator_generates := fun i => i.elim
  chi_ram_Q := fun i => i.elim
  Bj := fun i => i.elim
  acgBj := fun i => i.elim
  modBj := fun i => i.elim
  freeBj := fun i => i.elim
  finBj := fun i => i.elim
abbrev UnrPar : Type := {m : Multiset ℂ // (0 : ℂ) ∉ m}
def UnrPar.scale (a : UnrPar) (c : ℂ) (hc : c ≠ 0) : UnrPar :=
  ⟨a.1.map (· * c), fun h => by
    obtain ⟨x, hx, h0⟩ := Multiset.mem_map.1 h
    exact a.2 ((mul_eq_zero.1 h0).resolve_right hc ▸ hx)⟩
def UnrPar.add (a b : UnrPar) : UnrPar :=
  ⟨a.1 + b.1, fun h => (Multiset.mem_add.1 h).elim a.2 b.2⟩
theorem normV_cpow_ne_zero (w : PlE H) (s : ℂ) : ((normV w : ℕ) : ℂ) ^ s ≠ 0 := by
  have : Finite (𝓞 H.E ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have h : normV w ≠ 0 := Nat.card_pos.ne'
  exact fun h0 => h (by exact_mod_cast ((Complex.cpow_eq_zero_iff _ _).1 h0).1)
theorem normV_ne_zero (w : PlE H) : ((normV w : ℕ) : ℂ) ≠ 0 := by
  simpa using normV_cpow_ne_zero w 1
abbrev UnrFam (H : Host R) (a : ℕ) : Type :=
  {p : (PlE H → UnrPar) × ((H.E →+* ℂ) → Multiset ℂ) //
    (∀ w, Multiset.card (p.1 w).1 = a) ∧ ∀ τ, Multiset.card (p.2 τ) = a}
def negOneFam (H : Host R) : UnrFam H 1 :=
  ⟨(fun _ => ⟨{-1}, by simp⟩, fun _ => {0}), fun _ => rfl, fun _ => rfl⟩
set_option synthInstance.maxHeartbeats 400000 in

def nAut (N : NData R H what₂) [IsEmpty N.Loc] (pl : ∀ k, N.PlG k → PlE H)
    (h1 : ∀ k v, pl k v ∈ placesOver H.E (H.g k)) (h2 : ∀ k, Function.Injective (pl k))
    (h3 : ∀ k v v', ¬ IsConjPl H (pl k v) (pl k v')) : NAut N where
  LP := fun _ => UnrPar
  lpDim := fun a => Multiset.card a.1
  lpZero := fun _ => ⟨0, by simp⟩
  lpSum := UnrPar.add
  lpTw := fun {w} a s => a.scale (((normV w : ℕ) : ℂ) ^ ((s : ℝ) : ℂ)) (normV_cpow_ne_zero w _)
  lpChar := fun a χ => a.scale χ.1.prod (Multiset.prod_ne_zero χ.2)
  lpUnr := fun _ m => open Classical in ⟨m.filter (· ≠ 0), by simp⟩
  mono0 := fun _ => True
  unr := fun _ => True
  frobEig := fun a => a.1
  tempered := fun a => ∀ α ∈ a.1, ‖α‖ = 1
  inePol := fun a _ => (X - 1) ^ Multiset.card a.1
  items₂ := fun _ _ a => (X - 1) ^ Multiset.card a.1
  lpDim_zero := fun _ => rfl
  lpDim_sum := fun a b => Multiset.card_add _ _
  lpDim_tw := fun a s => Multiset.card_map _ _
  lpUnr_spec := fun _ m hm => by
    classical
    have h : m.filter (· ≠ 0) = m := Multiset.filter_eq_self.2 fun x hx h0 => hm (h0 ▸ hx)
    exact ⟨trivial, h, congrArg Multiset.card h⟩
  unr_sum := fun _ _ => by simp
  monomial_sum_iff := fun _ _ => by simp
  frobEig_sum := fun _ _ _ _ => rfl
  unr_tw := fun _ _ => Iff.rfl
  monomial_twist_iff := fun _ _ => Iff.rfl
  frobEig_tw := fun _ _ _ => rfl
  frobEig_char := fun a χ c _ _ _ h => by
    show a.1.map (· * χ.1.prod) = _
    rw [show χ.1 = {c} from h, Multiset.prod_singleton]
  lpDim_char := fun _ _ _ => Multiset.card_map _ _
  unr_char := fun _ _ _ _ _ => trivial
  monomial_char_iff := fun _ _ _ => Iff.rfl
  lpZero_unr := fun _ => trivial
  frobEig_zero := fun _ => rfl
  lpSum_zero := fun a => Subtype.ext (add_zero a.1)
  lpSum_comm := fun a b => Subtype.ext (add_comm a.1 b.1)
  lpSum_assoc := fun a b c => Subtype.ext (add_assoc a.1 b.1 c.1)
  lpTw_zero := fun a => Subtype.ext (by simp [UnrPar.scale])
  lpTw_add := fun {w} a s t => Subtype.ext (by
    simp [UnrPar.scale, Complex.cpow_add _ _ (normV_ne_zero w), mul_assoc])
  lpTw_sum := fun a b s => Subtype.ext (Multiset.map_add _ _ _)
  unr_eq_lpUnr := fun a _ => by
    classical
    have h : a.1.filter (· ≠ 0) = a.1 := Multiset.filter_eq_self.2 fun x hx h0 => a.2 (h0 ▸ hx)
    exact Subtype.ext h.symm
  unr_mono0 := fun _ _ => trivial
  frobEig_ne_zero := fun a _ => a.2
  frobEig_card := fun _ _ => rfl
  tempered_unr := fun _ _ => Iff.rfl
  inePol_sum := fun a b _ => by
    show (X - 1 : ℂ[X]) ^ Multiset.card (a.1 + b.1) = _
    rw [Multiset.card_add, pow_add]
  inePol_tw := fun a s _ _ => by
    show (X - 1 : ℂ[X]) ^ Multiset.card (a.1.map _) = _
    rw [Multiset.card_map]
  unr_iff_ine := fun _ => ⟨fun _ => ⟨trivial, fun _ _ => rfl⟩, fun _ => trivial⟩
  inertiaCharpoly_zero := fun _ _ => pow_zero _
  inertiaCharpoly_add := fun k _ a b => by
    show (X - 1 : (ZMod (H.g k))[X]) ^ Multiset.card (a.1 + b.1) = _
    rw [Multiset.card_add, pow_add]
  CG := UnrFam H
  csd := fun π => ∀ w w', IsConjPl H w w' → (π.1.1 w').1 = (π.1.1 w).1.map (·⁻¹)
  ralg := fun {a} π => ∀ τ, (π.1.2 τ).Nodup ∧ ∀ z ∈ π.1.2 τ, ∃ n : ℤ, z = (n : ℂ) + ((a : ℂ) - 1) / 2
  locG := fun π w => π.1.1 w
  locG_dim := fun π w => π.2.1 w
  locG_unr_ae := fun _ => Filter.Eventually.of_forall fun _ => trivial
  tw := fun π χ => ⟨(fun w => (π.1.1 w).scale (χ.1.1 w).1.prod (Multiset.prod_ne_zero (χ.1.1 w).2),
    fun τ => (π.1.2 τ).map (· + (χ.1.2 τ).sum)), fun w => (Multiset.card_map _ _).trans (π.2.1 w),
    fun τ => (Multiset.card_map _ _).trans (π.2.2 τ)⟩
  locG_tw := fun _ _ _ => rfl
  infG := fun π τ => π.1.2 τ
  infG_card := fun π τ => π.2.2 τ
  ralg_def := fun _ => Iff.rfl
  infG_tw := fun π χ τ s h => by
    show (π.1.2 τ).map (· + (χ.1.2 τ).sum) = _
    rw [show χ.1.2 τ = {s} from h, Multiset.sum_singleton]
  csd_tw := fun π χ hχ hπ w w' h => by
    show (π.1.1 w').1.map (· * (χ.1.1 w').1.prod) = ((π.1.1 w).1.map (· * (χ.1.1 w).1.prod)).map (·⁻¹)
    rw [hχ w w' h, hπ w w' h, Multiset.prod_map_inv', Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => (mul_inv _ _).symm
  csd_unr := fun π w w' h hc _ => ⟨trivial, h w w' hc⟩
  etaT := negOneFam H
  etaTinv := negOneFam H
  etaT_unr := fun _ => trivial
  etaT_inert := fun _ _ => rfl
  etaTinv_def := fun _ => ⟨trivial, by simp [negOneFam]⟩
  etaT_split := fun _ _ _ _ a b ha hb => by
    have ha' : (-1 : ℂ) = a := Multiset.singleton_inj.1 ha
    have hb' : (-1 : ℂ) = b := Multiset.singleton_inj.1 hb
    rw [← ha', ← hb']
    norm_num
  plGw := pl
  plGw_over := h1
  plGw_inj := h2
  plGw_nconj := h3
  iotaQ := fun i => isEmptyElim i
  iotaQC := fun i => isEmptyElim i
  iota_LL := fun i => isEmptyElim i
  iotaQ_alg := fun i => isEmptyElim i
  muC := fun i => isEmptyElim i
  muC_csd := fun i => isEmptyElim i
  AV := fun i => isEmptyElim i
  finAV := fun i => isEmptyElim i
  ptV := fun i => isEmptyElim i
  typeV := fun i => isEmptyElim i
  typeV_ne := fun i => isEmptyElim i
  typeV_indep := fun i => isEmptyElim i
  typeV_top := fun i => isEmptyElim i
  pt_surj := fun i => isEmptyElim i
  eig_dim := fun i => isEmptyElim i
  locV := fun i => isEmptyElim i
  satV := fun i => isEmptyElim i
  locV_unr := fun i => isEmptyElim i
  pt_loc := fun i => isEmptyElim i
  infWt := fun i => isEmptyElim i
  locW := fun i => isEmptyElim i
  satW := fun i => isEmptyElim i
  lab_loc := fun i => isEmptyElim i
  wdOf := fun i => isEmptyElim i
  wdOf_dim := fun i => isEmptyElim i
  wdOf_unr := fun i => isEmptyElim i
  wdOf_frob := fun i => isEmptyElim i
  wdOf_ine := fun i => isEmptyElim i
  wdOf_mono0 := fun i => isEmptyElim i
  IsCrysW := fun i => isEmptyElim i
  IsPotCrysW := fun i => isEmptyElim i
  IsdRW := fun i => isEmptyElim i
  jumpsW := fun i => isEmptyElim i
  wdOf_unrL := fun i => isEmptyElim i
  wdOf_mono0L := fun i => isEmptyElim i
  jumpsInf := fun i => isEmptyElim i
  locAutHodgeTateWeightsLevelZero := fun i => isEmptyElim i
  jumpsInf_def := fun i => isEmptyElim i
  locAut_hodgeTateWeightsLevelZero_def := fun i => isEmptyElim i
  chi_mu := fun i => isEmptyElim i
  kFbar := fun i => isEmptyElim i
def nBC {N : NData R H what₂} [IsEmpty N.Loc] (A : NAut N) : NBC A where
  AU := fun _ => Empty
  multAU := fun _ x => x.elim
  sphAU := fun _ x => x.elim
  locAU := fun _ x => x.elim
  satAU := fun _ x => x.elim
  satAU_card := fun _ x => x.elim
  Wt := fun _ => Empty
  infW := fun _ x => x.elim
  infW_card := fun _ x => x.elim
  wtAU := fun _ x => x.elim
  infW_alg := fun _ x => x.elim
  embAV := fun i => isEmptyElim i
  embAV_inj := fun i => isEmptyElim i
  embAV_loc := fun i => isEmptyElim i
  embAV_sat := fun i => isEmptyElim i
  embAV_sph := fun i => isEmptyElim i
  embAV_inf := fun i => isEmptyElim i
section Twist
variable [NumberField what₂.LL] [StarRing what₂.LL] (LL0 : IntermediateField ℚ what₂.LL)
set_option synthInstance.maxHeartbeats 400000 in

def nTw (N : NData R H what₂) [IsEmpty N.Loc] : NTw R H what₂ LL0 N where
  cc := (exists_isCMConjOm H N.Om).choose
  cc_cm := (exists_isCMConjOm H N.Om).choose_spec
  Tw := Empty
  l := fun i => isEmptyElim i
  lPrime := fun i => isEmptyElim i
  O0 := fun i => isEmptyElim i
  crO0 := fun i => isEmptyElim i
  twistBaseCoefficientRing_isDomain := fun i => isEmptyElim i
  twistBaseCoefficientRing_isDVR := fun i => isEmptyElim i
  algO0 := fun i => isEmptyElim i
  twistBaseCoefficientRing_finite_padic := fun i => isEmptyElim i
  twistBaseCoefficientRing_residueField_finite := fun i => isEmptyElim i
  topO0 := fun i => isEmptyElim i
  twistBaseCoefficientRing_topologicalRing := fun i => isEmptyElim i
  twistBaseCoefficientRing_isAdic := fun i => isEmptyElim i
  emb0 := fun i => isEmptyElim i
  emb0b := fun i => isEmptyElim i
  restX_coefficientEmbedding_conj := fun i => isEmptyElim i
  O := fun i => isEmptyElim i
  crO := fun i => isEmptyElim i
  domO := fun i => isEmptyElim i
  dvrO := fun i => isEmptyElim i
  algO := fun i => isEmptyElim i
  O_inj := fun i => isEmptyElim i
  O_l := fun i => isEmptyElim i
  topO := fun i => isEmptyElim i
  trO := fun i => isEmptyElim i
  O_adic := fun i => isEmptyElim i
  resO_ac := fun i => isEmptyElim i
  O_complete := fun i => isEmptyElim i
  Ok := fun i => isEmptyElim i
  crOk := fun i => isEmptyElim i
  domOk := fun i => isEmptyElim i
  dvrOk := fun i => isEmptyElim i
  algOk := fun i => isEmptyElim i
  Ok_inj := fun i => isEmptyElim i
  Ok_fin := fun i => isEmptyElim i
  zk := fun i => isEmptyElim i
  zk_prim := fun i => isEmptyElim i
  Ok_gen := fun i => isEmptyElim i
  pD := fun i => isEmptyElim i
  pD_eq := fun i => isEmptyElim i
  delta := fun i => isEmptyElim i
  delta_open := fun i => isEmptyElim i
  delta_anti := fun i => isEmptyElim i
  delta_ram := fun i => isEmptyElim i
  delta_15 := fun i => isEmptyElim i
  delta_tame := fun i => isEmptyElim i
  chi1 := fun i => isEmptyElim i
  twistCharacterFamily_continuous := fun i => isEmptyElim i
  twistCharacterFamily_unramified := fun i => isEmptyElim i
  twistCharacterFamily_at_auxiliaryPlaces := fun i => isEmptyElim i
  twistCharacterFamily_tame := fun i => isEmptyElim i
  Sig := fun i => isEmptyElim i
  finSig := fun i => isEmptyElim i
  jS := fun i => isEmptyElim i
  jS_range := fun i => isEmptyElim i
  side := fun i => isEmptyElim i
  rhoS := fun i => isEmptyElim i
  rhoS_cont := fun i => isEmptyElim i
  S0 := fun i => isEmptyElim i
  twistExcludedPlaces_contains_residueChar := fun i => isEmptyElim i
  placesOver_subset_exceptional := fun i => isEmptyElim i
  primes_subset_exceptional := fun i => isEmptyElim i
  B := fun i => isEmptyElim i
  acgB := fun i => isEmptyElim i
  modB := fun i => isEmptyElim i
  freeB := fun i => isEmptyElim i
  finB := fun i => isEmptyElim i
  Theta := fun i => isEmptyElim i
  ThetaPsi := fun i => isEmptyElim i
  ThetaPsi_one := fun i => isEmptyElim i
  hk := fun i => isEmptyElim i
  hk_zero := fun i => isEmptyElim i
  hEig := fun i => isEmptyElim i
  abelian₂ := fun i => isEmptyElim i
  finLam := fun i => isEmptyElim i
  jL := fun i => isEmptyElim i
  sideL := fun i => isEmptyElim i
  s2 := fun i => isEmptyElim i
  jL_range := fun i => isEmptyElim i
  lamG := fun i => isEmptyElim i
  lamG_cont := fun i => isEmptyElim i
  lamG_unr := fun i => isEmptyElim i
  lamG_pD := fun i => isEmptyElim i
  lamG_anti := fun i => isEmptyElim i
  Xv := fun i => isEmptyElim i
  Xv_def := fun i => isEmptyElim i
  qs := fun i => isEmptyElim i
  qs_sq := fun i => isEmptyElim i
  qs_conj := fun i => isEmptyElim i
  RCG := fun i => isEmptyElim i
  grpRCG := fun i => isEmptyElim i
  finRCG := fun i => isEmptyElim i
  RCG_l := fun i => isEmptyElim i
  art := fun i => isEmptyElim i
  art_surj := fun i => isEmptyElim i
  art_cont := fun i => isEmptyElim i
  art_anti := fun i => isEmptyElim i
  art_unr := fun i => isEmptyElim i
  art_univ := fun i => isEmptyElim i
  res := fun i => isEmptyElim i
  res_art := fun i => isEmptyElim i
  th := fun i => isEmptyElim i
  twOf := fun i => isEmptyElim i
  twSide := fun i => isEmptyElim i
  twOf_l := fun i => isEmptyElim i
  twist₂ := fun i => isEmptyElim i
  twO_emb := fun i => isEmptyElim i
  psiL := fun i => isEmptyElim i
  psiL_ord := fun i => isEmptyElim i
  psiL_open := fun i => isEmptyElim i
  psiL_anti := fun i => isEmptyElim i
  psiL_ram := fun i => isEmptyElim i
  psiL_l := fun i => isEmptyElim i
  chi_tw := fun i => isEmptyElim i
variable {LL0}
set_option synthInstance.maxHeartbeats 400000 in

def nExp {N : NData R H what₂} (tw : NTw R H what₂ LL0 N) [IsEmpty tw.Tw] : NExp R H what₂ LL0 N tw where
  U := ⊥
  eLL0 := fun _ => 0
  Fm := fun i => isEmptyElim i
  acgFm := fun i => isEmptyElim i
  modFmK := fun i => isEmptyElim i
  modFmO := fun i => isEmptyElim i
  towFm := fun i => isEmptyElim i
  fdFm := fun i => isEmptyElim i
  actG := fun i => isEmptyElim i
  psiU := fun i => isEmptyElim i
  eAlg := fun i => isEmptyElim i
  eAlg_def := fun i => isEmptyElim i
  eAlg_idem := fun i => isEmptyElim i
  eAlg_central := fun i => isEmptyElim i
  Bsup := fun i => isEmptyElim i
  Dat := fun i => isEmptyElim i
  th := fun i => isEmptyElim i
  lev := fun i => isEmptyElim i
  thPsi := fun i => isEmptyElim i
  thPsi_one := fun i => isEmptyElim i
  thU := fun i => isEmptyElim i
  twPsi := fun i => isEmptyElim i
  twPsi_one := fun i => isEmptyElim i
  twDel := fun i => isEmptyElim i
  delU := fun i => isEmptyElim i
  delU_unr := fun i => isEmptyElim i
  delU_l := fun i => isEmptyElim i
  delU_anti := fun i => isEmptyElim i
  delU_open := fun i => isEmptyElim i
  delU_res := fun i => isEmptyElim i
  delU_conj := fun i => isEmptyElim i
  MtV := fun i => isEmptyElim i
  acgMt := fun i => isEmptyElim i
  modMtK := fun i => isEmptyElim i
  modMtO := fun i => isEmptyElim i
  towMt := fun i => isEmptyElim i
  fdMt := fun i => isEmptyElim i
  MtLat := fun i => isEmptyElim i
  MtLat_fg := fun i => isEmptyElim i
  MtLat_span := fun i => isEmptyElim i
  thP := fun i => isEmptyElim i
  hkF := fun i => isEmptyElim i
  embB := fun i => isEmptyElim i
  embB_inj := fun i => isEmptyElim i
  eH := fun i => isEmptyElim i
  eH_idem := fun i => isEmptyElim i
set_option synthInstance.maxHeartbeats 400000 in

def nTh {N : NData R H what₂} {tw : NTw R H what₂ LL0 N} [IsEmpty tw.Tw] (ex : NExp R H what₂ LL0 N tw) :
    NTh R H what₂ LL0 N tw ex where
  iC := fun i => isEmptyElim i
  iC_int := fun i => isEmptyElim i
  aL := fun i => isEmptyElim i
  aL_g := fun i => isEmptyElim i
  aL_off := fun i => isEmptyElim i
  Pt := fun i => isEmptyElim i
  ev := fun i => isEmptyElim i
  ev_smul := fun i => isEmptyElim i
  ev_inj := fun i => isEmptyElim i
  Lt := fun i => isEmptyElim i
  acgLt := fun i => isEmptyElim i
  modLt := fun i => isEmptyElim i
  freeLt := fun i => isEmptyElim i
  finLt := fun i => isEmptyElim i
  Let := fun i => isEmptyElim i
  finLet := fun i => isEmptyElim i
  Harm := fun i => isEmptyElim i
  Ctr := fun i => isEmptyElim i
  ctrC := fun i => isEmptyElim i
  Harm_def := fun i => isEmptyElim i
  thV := fun i => isEmptyElim i
  thV_add := fun i => isEmptyElim i
  thV_smul := fun i => isEmptyElim i
  thV_addP := fun i => isEmptyElim i
  thV_smulP := fun i => isEmptyElim i
  datPhi := fun i => isEmptyElim i
  datP := fun i => isEmptyElim i
  recDet := fun i => isEmptyElim i
  Kq := fun i => isEmptyElim i
  grpKq := fun i => isEmptyElim i
  actK := fun i => isEmptyElim i
  actK_one := fun i => isEmptyElim i
  actK_mul := fun i => isEmptyElim i
  recDetq := fun i => isEmptyElim i
  recDetq_mem := fun i => isEmptyElim i
  recDet_act := fun i => isEmptyElim i
  recDetq_act := fun i => isEmptyElim i
  hkIdx := fun i => isEmptyElim i
  finHk := fun i => isEmptyElim i
  hkMove := fun i => isEmptyElim i
  hkU := fun i => isEmptyElim i
  hk_ev := fun i => isEmptyElim i
  MaximalUnramifiedExtension := fun i => isEmptyElim i
  FmUr := fun i => isEmptyElim i
  FmUr_smul := fun i => isEmptyElim i
  FmUr_span := fun i => isEmptyElim i
  Bsup_def := fun i => isEmptyElim i
end Twist
end Records
section Types
variable {H : Host R} {what₂ : Rows.Data R}
open Classical in

def unipSer (K : Type) [Field K] (r : ℕ) (A : Type) [Ring A] (f : K[X]) : A :=
  if f = (X - 1) ^ r then 1 else 0
theorem unip_coeff_zero (K : Type) [Field K] (r : ℕ) : ((X - 1 : K[X]) ^ r).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]
  simp
theorem unipSer_sum (K : Type) [Field K] [Finite K] (r : ℕ) (A : Type) [Ring A] :
    ∃ S : Finset K[X], (∀ f, f ∈ S ↔ f.Monic ∧ f.natDegree = r ∧ f.coeff 0 ≠ 0) ∧
      ∑ f ∈ S, unipSer K r A f = 1 := by
  classical
  have hfin : {f : K[X] | f.Monic ∧ f.natDegree = r ∧ f.coeff 0 ≠ 0}.Finite :=
    (Set.finite_range (Formalism.CyclotomicNorms.monicOf (K := K) (N := r))).subset fun f hf =>
      ⟨_, Formalism.CyclotomicNorms.Sqf.monicOf_coeffs f hf.1 hf.2.1⟩
  refine ⟨hfin.toFinset, fun f => hfin.mem_toFinset, ?_⟩
  unfold unipSer
  rw [Finset.sum_ite_eq', if_pos]
  exact hfin.mem_toFinset.2 ⟨(monic_unip r).1, (monic_unip r).2, unip_coeff_zero K r⟩
theorem rootsBar_unip (g : ℕ) [Fact g.Prime] (n : ℕ) :
    Formalism.CyclotomicNorms.rootsBar ((X - 1 : (ZMod g)[X]) ^ n) = Multiset.replicate n 1 := by
  unfold Formalism.CyclotomicNorms.rootsBar
  rw [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one, roots_pow, ← C_1, roots_X_sub_C,
    Multiset.nsmul_singleton]
def cenTriv (Γ : Type) [Group Γ] (V : Type) [AddCommGroup V] [Module ℂ V] :
    Subalgebra.center ℂ (MonoidAlgebra ℂ Γ) →ₐ[ℂ] Module.End ℂ V :=
  (MonoidAlgebra.lift ℂ (Module.End ℂ V) Γ 1).comp (Subalgebra.val _)
set_option synthInstance.maxHeartbeats 400000 in

def nTypes (N : NData R H what₂) [IsEmpty N.Loc] (pl : ∀ k, N.PlG k → PlE H)
    (h1 : ∀ k v, pl k v ∈ placesOver H.E (H.g k)) (h2 : ∀ k, Function.Injective (pl k))
    (h3 : ∀ k v v', ¬ IsConjPl H (pl k v) (pl k v'))
    (hc : ∀ k, H.g k % (H.QS * H.q * H.d) = 1)
    (hB : Disjoint (Formalism.CyclotomicNorms.BB R.r (H.g 0)) (Formalism.CyclotomicNorms.BB R.r (H.g 1)))
    (tg : ∀ k, N.PlG k → G H.E N.Om) (htg : ∀ k v, TameGenAt (N.plOm.1 (pl k v)) (tg k v)) :
    NTypes (nAut N pl h1 h2 h3) where
  Mray := H.K
  Mray_gal := inferInstance
  Mray_ab := fun σ τ => Subsingleton.elim _ _
  Mray_unr := fun p _ h => by
    rw [discr_K, dvd_neg] at h
    exact Dvd.dvd.mul_left (by exact_mod_cast h) _
  g_Mray := fun k => split_K H (H.g_prime k) (hc k)
  g_cond := hc
  BB_disj := hB
  bc := fun _ => {(R.r, 1)}
  bc_pos := fun _ p hp => by
    have := two_le_r R
    rw [Multiset.mem_singleton.1 hp]
    exact ⟨by show 0 < R.r; omega, one_pos⟩
  bc_sum := fun _ => by simp
  rbar := fun _ _ => 1
  rbar_open := fun _ _ => by
    rw [MonoidHom.ker_one]
    exact isOpen_univ
  tg := tg
  tg_mem := fun k v => (htg k v).1
  tg_gen := htg
  iota := fun k _ w => (@exists_iota (H.g k) _ ⟨H.g_prime k⟩ ⟨what₂.places.resChar_prime w⟩).choose
  iota_inj := fun k _ w => (@exists_iota (H.g k) _ ⟨H.g_prime k⟩ ⟨what₂.places.resChar_prime w⟩).choose_spec
  teichC := fun k => (@exists_teichC (H.g k) ⟨H.g_prime k⟩).choose
  teichC_inj := fun k => (@exists_teichC (H.g k) ⟨H.g_prime k⟩).choose_spec
  inertiaCharpoly_type := fun k v L _ => by
    haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    show (X - 1 : ℂ[X]) ^ Multiset.card L.1 =
      ((Formalism.CyclotomicNorms.rootsBar ((X - 1 : (ZMod (H.g k))[X]) ^ Multiset.card L.1)).map _).prod
    rw [rootsBar_unip, Multiset.map_replicate, Multiset.prod_replicate, map_one, C_1]
  eSer := fun k => @unipSer (ZMod (H.g k)) (@ZMod.instField _ ⟨H.g_prime k⟩) R.r _ _
  eSer_idem := fun k f => by
    unfold unipSer
    split_ifs <;> simp
  eSer_central := fun k f a => by
    unfold unipSer
    split_ifs <;> simp
  eSer_orth := fun k f f' h => by
    unfold unipSer
    split_ifs with a b
    · exact absurd (a.trans b.symm) h
    all_goals simp
  eSer_zero := fun k f h => by
    haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    refine if_neg fun h0 => h ?_
    rw [h0]
    exact ⟨(monic_unip _).1, (monic_unip _).2, unip_coeff_zero _ _⟩
  eSer_sum := fun k => haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩; unipSer_sum _ _ _
  cenAmb := fun _ => cenTriv _ _
  cenMt := fun _ _ => cenTriv _ _
  Par := Unit
  labPar := fun _ _ _ => (X - 1) ^ R.r
  labPar_monic := fun k _ _ => haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩; monic_unip _
  locPar := fun _ _ => ⟨Multiset.replicate R.r 1, by simp [Multiset.mem_replicate]⟩
  locPar_dim := fun _ _ => Multiset.card_replicate _ _
  labPar_def := fun k _ _ => by
    show _ = (X - 1 : (ZMod (H.g k))[X]) ^ Multiset.card (Multiset.replicate R.r (1 : ℂ))
    rw [Multiset.card_replicate]
  MtPar := fun _ _ _ => ⊤
  AmbPar := fun _ _ => ⊤
  heckeLoc_gamma_places := fun i => isEmptyElim i
  chiT_tg := fun i => isEmptyElim i
end Types
def adapt {B : Base} {C : Cols B} (W : RowsRest B C) : RowsRest B C :=
  { W with
    shaLen := shaTrue B.host
    shaLen_nonneg := shaTrue_nonneg B.host
    etaJ := fun _ _ => 0
    etaJ_nonneg := fun _ _ => le_rfl
    eOp := fun _ => 0
    eOp_idem := fun _ => LinearMap.zero_comp _
    eOp_sa := fun _ => LinearMap.IsSymmetric.zero
    eMt := fun _ _ => 0
    eMt_idem := fun _ _ => LinearMap.zero_comp _
    eMt_sa := fun _ _ => LinearMap.IsSymmetric.zero
    eMt_LL := fun μ j _ => ⟨0, map_zero (W.jMt μ j)⟩ }
end GlobalTheory.Mem.GaloisStage
end


