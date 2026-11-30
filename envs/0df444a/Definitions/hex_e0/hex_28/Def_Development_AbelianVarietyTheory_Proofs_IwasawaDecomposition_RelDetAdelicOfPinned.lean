-- Prove2me | Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T03:21:48.836234+00:00
-- url     : https://prove2.me/theorems/e02877ec-8590-543d-af10-e22c1bc83184
-- title:
--   Rel Det Adelic Of Pinned
-- statement:
--   Definitions and structural lemmas for Rel Det Adelic Of Pinned, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RelDetAdelicOfPinned.lean

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4f.hex_68.Thm_GlobalTheory_Mem_Chr_DetOrd_isFractional_detSub
import Theorems.hex_e3.hex_b2.Thm_GlobalTheory_Mem_Chr_IdlFact_finite_valAt_ne_one
import Theorems.hex_90.hex_da.Thm_GlobalTheory_Mem_Chr_IdlFact_valAt_apply
import Theorems.hex_f9.hex_ef.Thm_GlobalTheory_Mem_Chr_IdlFact_valAt_ne_zero
import Theorems.hex_af.hex_29.Thm_GlobalTheory_Mem_Chr_conjPl_main
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_ff.hex_ae.Thm_GlobalTheory_Mem_Chr_mem_KD_sup_unitIdl_iff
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
namespace GlobalTheory.Mem.NormOneIdeal
section Field
variable {L : Type} [Field L] [NumberField L]
def idealExp (n : HeightOneSpectrum (𝓞 L) → ℤ) : FractionalIdeal (𝓞 L)⁰ L :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 L), (v.asIdeal : FractionalIdeal (𝓞 L)⁰ L) ^ n v
theorem idealExp_ne_zero (n : HeightOneSpectrum (𝓞 L) → ℤ) : idealExp n ≠ 0 := by
  refine finprod_induction (fun I : FractionalIdeal (𝓞 L)⁰ L => I ≠ 0) one_ne_zero
    (fun _ _ => mul_ne_zero) fun v => zpow_ne_zero _ ?_
  simpa using v.ne_bot
theorem count_idealExp {n : HeightOneSpectrum (𝓞 L) → ℤ} (h : {v | n v ≠ 0}.Finite) (v : HeightOneSpectrum (𝓞 L)) :
    FractionalIdeal.count L v (idealExp n) = n v :=
  FractionalIdeal.count_finprod L v _ (Filter.eventually_cofinite.2 h)
variable {N : ℕ}
def detFI (M : Submodule (𝓞 L) (Fin N → L)) (h : M.FG) : FractionalIdeal (𝓞 L)⁰ L :=
  ⟨detSub M, isFractional_detSub M h⟩
end Field
section Adelic
open Formalism.L2.Herm Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
variable {Q : HeightOneSpectrum (𝓞 E)} {ν : Valuation (E ⊗[F] Af F) ℤᵐ⁰}
  (h1 : ∀ x : E, ν (inclE (F := F) (Af F) x) = Q.valuation E x) (h2 : ∀ y ∈ intAf F E, ν y ≤ 1)
include h1 h2
variable [StarRing E]
end Adelic
section Host
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
def bar (w : HeightOneSpectrum (𝓞 H.E)) : HeightOneSpectrum (𝓞 H.E) :=
  (existsUnique_conjPl H.conj.toRingEquiv w).choose
theorem val_bar (w : HeightOneSpectrum (𝓞 H.E)) (x : H.E) : (bar H w).valuation H.E (H.conj x) = w.valuation H.E x :=
  (existsUnique_conjPl H.conj.toRingEquiv w).choose_spec.1 x
theorem isConjPl_iff (w w' : HeightOneSpectrum (𝓞 H.E)) : IsConjPl H w w' ↔ w' = bar H w := by
  rw [conjPl_main.2.1 R H w w']
  exact ⟨(existsUnique_conjPl H.conj.toRingEquiv w).choose_spec.2 w', fun h => h ▸ val_bar H w⟩
theorem conj_conj (x : H.E) : H.conj (H.conj x) = x := by
  letI := H.cmStar
  have hs : ∀ x : H.E, star x = H.conj x := bridge_star_holds R H
  rw [← hs, ← hs, star_star]
theorem val_conj (w : HeightOneSpectrum (𝓞 H.E)) (x : H.E) : w.valuation H.E (H.conj x) = (bar H w).valuation H.E x := by
  rw [← val_bar H w, conj_conj]
theorem bar_bar (w : HeightOneSpectrum (𝓞 H.E)) : bar H (bar H w) = w :=
  ((existsUnique_conjPl H.conj.toRingEquiv (bar H w)).choose_spec.2 w fun x => val_conj H w x).symm
def expo (a : Ideles H.E) (w : HeightOneSpectrum (𝓞 H.E)) : ℤ := log (valAt (bar H w) a) - log (valAt w a)
theorem expo_finite (a : Ideles H.E) : {w | expo H a w ≠ 0}.Finite := by
  have h := finite_valAt_ne_one a
  refine (h.union (h.image (bar H))).subset fun w hw => ?_
  by_contra hn
  simp only [Set.mem_union, not_or, Set.mem_setOf_eq, not_not] at hn
  have h2 : valAt (bar H w) a = 1 := by
    by_contra h3
    exact hn.2 ⟨bar H w, h3, bar_bar H w⟩
  exact hw (by simp [expo, hn.1, h2])
theorem expo_mul (a b : Ideles H.E) (w : HeightOneSpectrum (𝓞 H.E)) : expo H (a * b) w = expo H a w + expo H b w := by
  simp only [expo, map_mul, log_mul (valAt_ne_zero _ _) (valAt_ne_zero _ _)]
  ring
def normIdeal : Ideles H.E →* FractionalIdeal (𝓞 H.E)⁰ H.E where
  toFun a := idealExp (expo H a)
  map_one' := GlobalTheory.Idele.eq_of_count_eq (idealExp_ne_zero _) one_ne_zero fun w => by
    rw [count_idealExp (expo_finite H _), FractionalIdeal.count_one]
    simp [expo]
  map_mul' a b := GlobalTheory.Idele.eq_of_count_eq (idealExp_ne_zero _)
    (mul_ne_zero (idealExp_ne_zero _) (idealExp_ne_zero _)) fun w => by
      rw [FractionalIdeal.count_mul _ w (idealExp_ne_zero _) (idealExp_ne_zero _), count_idealExp (expo_finite H _),
        count_idealExp (expo_finite H _), count_idealExp (expo_finite H _), expo_mul]
theorem normIdeal_ne_zero (a : Ideles H.E) : normIdeal H a ≠ 0 := idealExp_ne_zero _
theorem count_normIdeal (a : Ideles H.E) (w : HeightOneSpectrum (𝓞 H.E)) :
    FractionalIdeal.count H.E w (normIdeal H a) = expo H a w := count_idealExp (expo_finite H a) w
theorem normIdeal_eq_one_iff (a : Ideles H.E) : normIdeal H a = 1 ↔ a ∈ KD H ⊔ unitIdl H.E := by
  rw [mem_KD_sup_unitIdl_iff]
  constructor
  · intro h w w' hw
    obtain rfl := (isConjPl_iff H w w').1 hw
    have := count_normIdeal H a w
    rw [h, FractionalIdeal.count_one, expo, eq_comm, sub_eq_zero] at this
    rw [← valAt_apply, ← valAt_apply, ← exp_log (valAt_ne_zero w a), ← this, exp_log (valAt_ne_zero _ a)]
  · intro h
    refine GlobalTheory.Idele.eq_of_count_eq (normIdeal_ne_zero H a) one_ne_zero fun w => ?_
    have := h w _ ((isConjPl_iff H w _).2 rfl)
    rw [← valAt_apply, ← valAt_apply] at this
    rw [count_normIdeal, FractionalIdeal.count_one, expo, this, sub_self]
def classIdeal : DtT H ⧸ UOT H →* FractionalIdeal (𝓞 H.E)⁰ H.E :=
  QuotientGroup.lift (UOT H)
    (QuotientGroup.lift (KD H) (normIdeal H) fun a ha => (normIdeal_eq_one_iff H a).2 (Subgroup.mem_sup_left ha))
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact (normIdeal_eq_one_iff H a).2 (Subgroup.mem_sup_right ha))
end Host
section Record
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Herm Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Record
end GlobalTheory.Mem.NormOneIdeal


