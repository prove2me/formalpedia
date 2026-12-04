-- Prove2me | Definitions.hex_43.hex_4e.Def_Formalism_LocalToGlobal_Columns_TwistedLocalisationComparable
-- name    : Formalism_LocalToGlobal_Columns_TwistedLocalisationComparable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:42:58.822632+00:00
-- url     : https://prove2.me/theorems/434e77c0-351b-57ec-807c-5f20df5d794d
-- title:
--   Twisted Localisation Comparable
-- statement:
--   Definitions and structural lemmas for Twisted Localisation Comparable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwistedLocalisationComparable.lean

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_d9.Thm_Formalism_L2_Col_mem_locRing
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_ff.hex_95.Thm_Formalism_L2_DIV_basisAtEx
import Theorems.hex_ec.hex_5c.Thm_Formalism_L2_DIV_lc_entries_same
import Theorems.hex_dd.hex_e4.Thm_Formalism_L2_DIV_nb_entries
import Theorems.hex_83.hex_62.Thm_Formalism_L2_DIV_nb_sandwich_fam
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
section Loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem det_mem_subring_of_entries_mem (R0 : Subring K) (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ R0) : A.det ∈ R0 := by
  rw [Matrix.det_apply]
  refine R0.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (R0.prod_mem fun i _ => h _ _) _
theorem zpow_mem_subring (R0 : Subring K) {u : K} (h1 : u ∈ R0) (h2 : u⁻¹ ∈ R0) (e : ℤ) : u ^ e ∈ R0 := by
  rcases e with m | m
  · show u ^ ((m : ℕ) : ℤ) ∈ R0
    rw [zpow_natCast]
    exact R0.pow_mem h1 m
  · rw [zpow_negSucc, ← inv_pow]
    exact R0.pow_mem h2 _
theorem scaled_zpow_mem_subring (R0 : Subring K) {c u : K} (h1 : c * u ∈ R0) (h2 : c * u⁻¹ ∈ R0) (e : ℤ) : c ^ e.natAbs * u ^ e ∈ R0 := by
  rcases e with m | m
  · show c ^ m * u ^ ((m : ℕ) : ℤ) ∈ R0
    rw [zpow_natCast, ← mul_pow]
    exact R0.pow_mem h1 m
  · show c ^ (m + 1) * u ^ (Int.negSucc m) ∈ R0
    rw [zpow_negSucc, ← inv_pow, ← mul_pow]
    exact R0.pow_mem h2 _
theorem integer_mem_local_ring (w : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) : algebraMap (𝓞 K) K r ∈ locRing w :=
  ⟨1, one_mem _, by rw [one_smul]; exact Submodule.mem_one.2 ⟨r, rfl⟩⟩
theorem det_change_of_basis_mem_locRing (w : HeightOneSpectrum (𝓞 K)) {M : Submodule (𝓞 K) (Fin n → K)} {B B' : GL (Fin n) K}
    (hB : IsBasisAt w M B) (hB' : IsBasisAt w M B') :
    ((B'⁻¹ * B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det ∈ locRing w :=
  det_mem_subring_of_entries_mem _ _ fun a b => (mem_locRing w _).2 (lc_entries_same w hB hB' a b)
theorem det_bound_common_denominator (w : HeightOneSpectrum (𝓞 K)) {M : Submodule (𝓞 K) (Fin n → K)} {B : GL (Fin n) K} (hB : IsBasisAt w M B) (d : 𝓞 K)
    (h1 : ∀ x ∈ M, d • x ∈ colLat (1 : GL (Fin n) K)) (h2 : ∀ x ∈ colLat (1 : GL (Fin n) K), d • x ∈ M) :
    algebraMap (𝓞 K) K (d ^ n) * (B : Matrix (Fin n) (Fin n) K).det ∈ locRing w ∧
    algebraMap (𝓞 K) K (d ^ n) * ((B : Matrix (Fin n) (Fin n) K).det)⁻¹ ∈ locRing w := by
  obtain ⟨hE1, hE2⟩ := Formalism.L2.DIV.nb_entries w M B hB d h1 h2
  have key : ∀ A : Matrix (Fin n) (Fin n) K, (∀ a b, algebraMap (𝓞 K) K d * A a b ∈ locRing w) →
      algebraMap (𝓞 K) K (d ^ n) * A.det ∈ locRing w := by
    intro A hA
    have h3 := det_mem_subring_of_entries_mem (locRing w) (algebraMap (𝓞 K) K d • A)
      (fun a b => by rw [Matrix.smul_apply, smul_eq_mul]; exact hA a b)
    rwa [Matrix.det_smul, Fintype.card_fin, ← map_pow] at h3
  refine ⟨key _ (fun a b => hE1 a b), ?_⟩
  have h4 := key _ (fun a b => hE2 a b)
  first
    | rwa [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h4
    | simpa [Matrix.coe_units_inv, Matrix.det_nonsing_inv] using h4
variable {ι : Type} [Fintype ι]
theorem det_twist_inv_mul (lam : ι → DomWeight n) (B : ι → GL (Fin n) K) : detTwK lam B⁻¹ * detTwK lam B = 1 := by
  simp only [detTwK, detPow, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun τ _ => ?_
  rw [← Units.val_mul, ← mul_zpow, Pi.inv_apply, map_inv, inv_mul_cancel, one_zpow, Units.val_one]
theorem det_twist_inv_mul_det_twist_mem_locRing (lam : ι → DomWeight n) (w : HeightOneSpectrum (𝓞 K)) {M : ι → Submodule (𝓞 K) (Fin n → K)}
    {B B' : ι → GL (Fin n) K} (hB : ∀ τ, IsBasisAt w (M τ) (B τ)) (hB' : ∀ τ, IsBasisAt w (M τ) (B' τ)) :
    detTwK lam B'⁻¹ * detTwK lam B ∈ locRing w := by
  simp only [detTwK, detPow, ← Finset.prod_mul_distrib]
  refine Subring.prod_mem _ fun τ _ => ?_
  rw [Pi.inv_apply, ← Units.val_mul, ← mul_zpow, ← map_mul, Units.val_zpow_eq_zpow_val]
  refine zpow_mem_subring _ ?_ ?_ _
  · rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact det_change_of_basis_mem_locRing w (hB τ) (hB' τ)
  · rw [← Units.val_inv_eq_inv_val, ← map_inv, mul_inv_rev, inv_inv, Matrix.GeneralLinearGroup.val_det_apply]
    exact det_change_of_basis_mem_locRing w (hB' τ) (hB τ)
theorem det_twist_uniform_bound (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    ∃ dd : 𝓞 K, dd ≠ 0 ∧ ∀ (w : HeightOneSpectrum (𝓞 K)) (B : ι → GL (Fin n) K), (∀ τ, IsBasisAt w (M τ) (B τ)) →
      algebraMap (𝓞 K) K dd * detTwK lam B ∈ locRing w ∧ algebraMap (𝓞 K) K dd * detTwK lam B⁻¹ ∈ locRing w := by
  obtain ⟨d, hd, hdM⟩ := Formalism.L2.DIV.nb_sandwich_fam M hM
  refine ⟨∏ τ, (d ^ n) ^ (lam τ).detShift.natAbs, ?_, fun w B hB => ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (pow_ne_zero _ hd)
  · have hb : ∀ τ, (algebraMap (𝓞 K) K d) ^ n * (B τ : Matrix (Fin n) (Fin n) K).det ∈ locRing w ∧
        (algebraMap (𝓞 K) K d) ^ n * ((B τ : Matrix (Fin n) (Fin n) K).det)⁻¹ ∈ locRing w := fun τ => by
      simpa only [map_pow] using det_bound_common_denominator w (hB τ) d (hdM τ).1 (hdM τ).2
    simp only [detTwK, detPow, map_prod, map_pow, ← Finset.prod_mul_distrib]
    constructor
    · refine Subring.prod_mem _ fun τ _ => ?_
      rw [Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply]
      exact scaled_zpow_mem_subring _ (hb τ).1 (hb τ).2 _
    · refine Subring.prod_mem _ fun τ _ => ?_
      rw [Pi.inv_apply, map_inv, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
        Matrix.GeneralLinearGroup.val_det_apply]
      exact scaled_zpow_mem_subring _ (hb τ).2 (by rw [inv_inv]; exact (hb τ).1) _
def twLoc (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (w : HeightOneSpectrum (𝓞 K)) : Submodule (𝓞 K) K :=
  ⨅ (B : ι → GL (Fin n) K) (_ : ∀ τ, IsBasisAt w (M τ) (B τ)),
    (localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)).comap ((LinearMap.mulLeft K (detTwK lam B⁻¹)).restrictScalars (𝓞 K))
theorem twId_eq (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) : twId lam M = ⨅ w, twLoc lam M w := rfl
theorem mem_twLoc (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (w : HeightOneSpectrum (𝓞 K)) (a : K) :
    a ∈ twLoc lam M w ↔ ∀ B : ι → GL (Fin n) K, (∀ τ, IsBasisAt w (M τ) (B τ)) → detTwK lam B⁻¹ * a ∈ locRing w := by
  simp only [twLoc, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.mulLeft_apply]
  exact Iff.rfl
theorem mem_twLoc_iff (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (w : HeightOneSpectrum (𝓞 K))
    (B : ι → GL (Fin n) K) (hB : ∀ τ, IsBasisAt w (M τ) (B τ)) (a : K) :
    a ∈ twLoc lam M w ↔ detTwK lam B⁻¹ * a ∈ locRing w := by
  rw [mem_twLoc]
  constructor
  · intro h
    exact h B hB
  · intro h B' hB'
    have e : detTwK lam B'⁻¹ * a = (detTwK lam B'⁻¹ * detTwK lam B) * (detTwK lam B⁻¹ * a) := by
      calc detTwK lam B'⁻¹ * a = detTwK lam B'⁻¹ * a * (detTwK lam B⁻¹ * detTwK lam B) := by
            rw [det_twist_inv_mul, mul_one]
        _ = (detTwK lam B'⁻¹ * detTwK lam B) * (detTwK lam B⁻¹ * a) := by ring
    rw [e]
    exact (locRing w).mul_mem (det_twist_inv_mul_det_twist_mem_locRing lam w hB hB') h
end Loc
section Ideal
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ι : Type} [Fintype ι]
theorem twisted_localisation_comparable (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    ∃ dd : 𝓞 K, dd ≠ 0 ∧ (∀ w, ∀ x ∈ twLoc lam M w, dd • x ∈ localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) ∧
      (∀ w, ∀ x ∈ (1 : Submodule (𝓞 K) K), dd • x ∈ twLoc lam M w) := by
  obtain ⟨dd, hdd, hb⟩ := det_twist_uniform_bound lam M hM
  refine ⟨dd, hdd, fun w x hx => ?_, fun w x hx => ?_⟩
  · choose B hB using fun τ => Formalism.L2.DIV.basisAtEx K n (M τ) (hM τ) w
    have h1 := (mem_twLoc_iff lam M w B hB x).1 hx
    have e : dd • x = (algebraMap (𝓞 K) K dd * detTwK lam B) * (detTwK lam B⁻¹ * x) := by
      rw [Algebra.smul_def]
      calc algebraMap (𝓞 K) K dd * x
          = algebraMap (𝓞 K) K dd * x * (detTwK lam B⁻¹ * detTwK lam B) := by rw [det_twist_inv_mul, mul_one]
        _ = (algebraMap (𝓞 K) K dd * detTwK lam B) * (detTwK lam B⁻¹ * x) := by ring
    show dd • x ∈ locRing w
    rw [e]
    exact (locRing w).mul_mem (hb w B hB).1 h1
  · choose B hB using fun τ => Formalism.L2.DIV.basisAtEx K n (M τ) (hM τ) w
    rw [mem_twLoc_iff lam M w B hB]
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    have e : detTwK lam B⁻¹ * (dd • algebraMap (𝓞 K) K r) =
        (algebraMap (𝓞 K) K dd * detTwK lam B⁻¹) * algebraMap (𝓞 K) K r := by
      rw [Algebra.smul_def]
      ring
    rw [e]
    exact (locRing w).mul_mem (hb w B hB).2 (integer_mem_local_ring w r)
theorem twisted_ideal_fractional (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    IsFractional (nonZeroDivisors (𝓞 K)) (twId lam M) := by
  obtain ⟨dd, hdd, h1, -⟩ := twisted_localisation_comparable lam M hM
  refine ⟨dd, mem_nonZeroDivisors_of_ne_zero hdd, fun b hb => ?_⟩
  rw [twId_eq, Submodule.mem_iInf] at hb
  have hw : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K (dd • b) ≤ 1 := by
    intro w
    obtain ⟨s, hs, hx⟩ := h1 w b (hb w)
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 hx
    have hs1 : w.intValuation s = 1 :=
      le_antisymm (w.intValuation_le_one s) (not_lt.1 fun h => hs ((w.intValuation_lt_one_iff_mem s).1 h))
    have e : w.valuation K (dd • b) = w.valuation K (algebraMap (𝓞 K) K r) := by
      rw [hr, Algebra.smul_def s, map_mul, HeightOneSpectrum.valuation_of_algebraMap, hs1, one_mul]
    rw [e]
    exact w.valuation_le_one r
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (K := K) (x := dd • b) hw
  exact ⟨y, hy⟩
def twIdeal (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) :
    FractionalIdeal (nonZeroDivisors (𝓞 K)) K := ⟨twId lam M, twisted_ideal_fractional lam M hM⟩
variable [StarRing K] [IsTotallyComplex K]
end Ideal
section Norm
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {n : ℕ} {ι : Type} [Fintype ι]
end Norm
end Formalism.L2.Col


