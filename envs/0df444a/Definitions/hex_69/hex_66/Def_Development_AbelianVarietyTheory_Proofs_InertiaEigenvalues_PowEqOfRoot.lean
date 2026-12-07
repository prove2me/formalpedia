-- Prove2me | Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:40.175198+00:00
-- url     : https://prove2.me/theorems/696637b9-cf28-5910-9e7b-347bf964f4d3
-- title:
--   Pow Eq Of Root
-- statement:
--   Definitions and structural lemmas for Pow Eq Of Root, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PowEqOfRoot.lean

import Mathlib
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_76.hex_e9.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocF
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_b3.Thm_GlobalTheory_BKReal_Fq_pow_card
import Theorems.hex_58.hex_75.Thm_GlobalTheory_BKReal_Kunr_le_Kur
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_FinExtIntegers_dvr_complete
import Theorems.hex_91.hex_8f.Thm_GlobalTheory_MemLoc_PhiInj_exists_teich
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_27.hex_64.Thm_GlobalTheory_UnramSpan_exists_sum_rootsOfUnity
import Theorems.hex_81.hex_e4.Thm_GlobalTheory_UnramSpan_exists_teich
import Theorems.hex_6f.hex_95.Thm_P2M_Formalism_BasicNotions_Examples__LB_OL_resFinite_1895d1dcc471
import Theorems.hex_07.hex_a7.Thm_P2M_Formalism_BasicNotions_Examples__LB_toOm_injective_5840bbd4a71e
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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


set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal IsLocalRing Polynomial Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
namespace GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
theorem l_res : ((l : ℕ) : ResidueField ↥(OL K)) = 0 := by
  rw [← map_natCast (residue ↥(OL K))]
  exact (residue_eq_zero_iff _).mpr (l_mem_max K)
theorem exists_card : ∃ a : ℕ, a ≠ 0 ∧ Nat.card (ResidueField ↥(OL K)) = l ^ a := by
  have := OL_resFinite K
  have := Fintype.ofFinite (ResidueField ↥(OL K))
  have : CharP (ResidueField ↥(OL K)) l := (CharP.charP_iff_prime_eq_zero hl.out).2 (l_res K)
  obtain ⟨n, -, hn⟩ := FiniteField.card (ResidueField ↥(OL K)) l
  exact ⟨n, n.ne_zero, by rw [Nat.card_eq_fintype_card, hn]⟩
variable {K} {a : ℕ} [NeZero a]
omit [NeZero a] in

theorem res_pow (h : Nat.card (ResidueField ↥(OL K)) = l ^ a) (x : ResidueField ↥(OL K)) : x ^ l ^ a = x := by
  have := OL_resFinite K
  have := Fintype.ofFinite (ResidueField ↥(OL K))
  rw [← h, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem exists_teich (h : Nat.card (ResidueField ↥(OL K)) = l ^ a) (x : ↥(OL K)) :
    ∃ w : ↥(OL K), w ^ l ^ a = w ∧ residue _ w = residue _ x := by
  obtain ⟨_, hc, -⟩ := GlobalTheory.FinExtIntegers.dvr_complete K
  have h1 := one_lt_pow_l l a
  have hm : (X ^ l ^ a - X : (↥(OL K))[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  obtain ⟨w, hw, hx⟩ := HenselianRing.is_henselian (I := maximalIdeal ↥(OL K)) _ hm x (by
      rw [← residue_eq_zero_iff]; simp [res_pow h]) (by
      change IsUnit (residue _ _)
      have : ((l : ResidueField ↥(OL K))) ^ a = 0 := by rw [l_res, zero_pow (NeZero.ne a)]
      simp [derivative_X_pow, this])
  refine ⟨w, by simpa [sub_eq_zero] using hw, ?_⟩
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact hx
theorem exists_toOm (h : Nat.card (ResidueField ↥(OL K)) = l ^ a) (x : Om l) (hx : x ^ l ^ a = x) :
    ∃ w : ↥(OL K), toOm K w = x := by
  classical
  have := OL_resFinite K
  have := Fintype.ofFinite (ResidueField ↥(OL K))
  have h1 := one_lt_pow_l l a
  choose r hr using residue_surjective (R := ↥(OL K))
  choose s hs hs' using fun y => exists_teich h (r y)
  have hinj : Function.Injective fun y => toOm K (s y) := fun y z e => by
    rw [← hr y, ← hr z, ← hs', ← hs', toOm_injective K e]
  have hm : (X ^ l ^ a - X : (Om l)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  have hmem : ∀ y : Om l, y ∈ (X ^ l ^ a - X : (Om l)[X]).roots.toFinset ↔ y ^ l ^ a = y := fun y => by
    simp [mem_roots hm.ne_zero, sub_eq_zero]
  have hsub : Finset.univ.image (fun y => toOm K (s y)) = (X ^ l ^ a - X : (Om l)[X]).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
      rw [hmem, ← map_pow, hs]
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card, h]
      refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ h1]
  obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (hsub ▸ (hmem x).2 hx)
  exact ⟨_, hz⟩
theorem hasUnr (h : Nat.card (ResidueField ↥(OL K)) = l ^ a) : HasUnr a K :=
  ⟨IntermediateField.adjoin_le_iff.2 fun x hx => by
    obtain ⟨w, rfl⟩ := exists_toOm h x hx
    exact (w : ↥K.1).2⟩
theorem pow_eq_of_root (h : Nat.card (ResidueField ↥(OL K)) = l ^ a) {x : Om l} (hx : x ∈ K.1) {m : ℕ}
    (h0 : 0 < m) (hm : ¬ l ∣ m) (h1 : x ^ m = 1) : x ^ l ^ a = x := by
  have h2 : (⟨x, hx⟩ : ↥K.1) ∈ OL K := IsIntegral.of_pow h0 (by
    rw [show (⟨x, hx⟩ : ↥K.1) ^ m = 1 from Subtype.ext h1]; exact isIntegral_one)
  set y : ↥(OL K) := ⟨_, h2⟩
  have hy : y ^ m = 1 := Subtype.ext (Subtype.ext h1)
  obtain ⟨k, hk⟩ : ∃ k, l ^ a = k + 1 := ⟨l ^ a - 1, by have := one_lt_pow_l l a; omega⟩
  have hr0 : residue _ y ≠ 0 := ((IsUnit.of_pow_eq_one hy h0.ne').map _).ne_zero
  have hr : residue _ (y ^ k) = 1 := by
    have := res_pow h (residue _ y)
    rw [hk, pow_succ] at this
    rw [map_pow]
    exact mul_right_cancel₀ hr0 (by rw [this, one_mul])
  have hg := mul_geom_sum (y ^ k) m
  rw [← pow_mul, mul_comm k, pow_mul, hy, one_pow, sub_self] at hg
  have : CharP (ResidueField ↥(OL K)) l := (CharP.charP_iff_prime_eq_zero hl.out).2 (l_res K)
  have hs : ∑ i ∈ Finset.range m, (y ^ k) ^ i ≠ 0 := fun e => hm (by
    have := congrArg (residue _) e
    simp only [map_sum, map_pow (residue _) (y ^ k), hr, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, map_zero] at this
    exact (CharP.cast_eq_zero_iff _ l m).1 this)
  have h3 : y ^ k = 1 := sub_eq_zero.1 ((mul_eq_zero.1 hg).resolve_right hs)
  have h4 : x ^ k = 1 := congrArg (toOm K) h3
  rw [hk, pow_succ, h4, one_mul]
theorem Kunr_eq (h : Nat.card (ResidueField ↥(OL K)) = l ^ a) : Kunr l a = K0 K := by
  refine le_antisymm (le_inf (hasUnr h).le (Kunr_le_Kur l a)) ?_
  have key : ∀ c ∈ K0 K, ‖c‖ ≤ 1 → c ∈ Kunr l a := fun c hc h1 => by
    obtain ⟨n, z, ω, hω, rfl⟩ := GlobalTheory.UnramSpan.exists_sum_rootsOfUnity l K c hc h1
    refine sum_mem fun i _ => mul_mem (IntermediateField.algebraMap_mem _ _) ?_
    obtain ⟨h2, m, h0, hm, h3⟩ := hω i
    exact IntermediateField.subset_adjoin _ _ (pow_eq_of_root h h2.1 h0 hm h3)
  intro c hc
  rcases le_total ‖c‖ 1 with h1 | h1
  · exact key c hc h1
  · exact inv_mem_iff.1 (key _ (inv_mem hc) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1))
variable (l a) in

theorem free_Wq : Module.Free ℤ_[l] (Wq l a) := by
  have := GlobalTheory.TameFrob.finite_Wq l a
  have : FaithfulSMul ℤ_[l] (Wq l a) := (faithfulSMul_iff_algebraMap_injective _ _).2 fun u v h => by
    have := congrArg (GlobalTheory.TameFrob.iotaO l a) h
    simp only [GlobalTheory.TameFrob.iotaO_algebraMap] at this
    exact Subtype.val_injective ((algebraMap ℚ_[l] (Om l)).injective this)
  infer_instance
variable (l a) in

theorem finrank_Wq : Module.finrank ℤ_[l] (Wq l a) = a := by
  have := free_Wq l a
  have h := (splitEquiv (AlgHom.id ℤ_[l] (Wq l a))).toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange] at h
  simpa using h
attribute [local instance] GlobalTheory.TameFrob.algK GlobalTheory.TameFrob.isFractionRing in
variable (l a) in

theorem finrank_Kunr : Module.finrank ℚ_[l] ↥(Kunr l a) = a := by
  have := GlobalTheory.TameFrob.finite_Wq l a
  have : IsScalarTower ℤ_[l] (Wq l a) ↥(Kunr l a) := IsScalarTower.of_algebraMap_eq fun u =>
    Subtype.ext (GlobalTheory.TameFrob.iotaO_algebraMap l a u).symm
  rw [Algebra.IsAlgebraic.finrank_of_isFractionRing ℤ_[l] ℚ_[l] (Wq l a) ↥(Kunr l a), finrank_Wq]
variable (K)
def fK : ℕ := Module.finrank ℚ_[l] ↥(K0 K)
theorem card_res' : fK K ≠ 0 ∧ Nat.card (ResidueField ↥(OL K)) = l ^ fK K := by
  obtain ⟨a, ha, h⟩ := exists_card K
  have : NeZero a := ⟨ha⟩
  have e : fK K = a := by rw [fK, ← Kunr_eq h, finrank_Kunr]
  rw [e]
  exact ⟨ha, h⟩
instance : NeZero (fK K) := ⟨(card_res' K).1⟩
theorem card_res : Nat.card (ResidueField ↥(OL K)) = l ^ fK K := (card_res' K).2
instance : HasUnr (fK K) K := hasUnr (card_res K)
end GlobalTheory.AinfK


