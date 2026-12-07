-- Prove2me | solution 1 for GlobalTheory.TriBasis.tri_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:45:07.258129+00:00
-- url     : https://prove2.me/submissions/2040261a-6031-4f00-bf63-91157033ee6a

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TriangularSystemMonomialProductsBasis
import Theorems.hex_31.hex_bf.Thm_GlobalTheory_TriBasis_Led_pow
import Theorems.hex_ef.hex_dd.Thm_GlobalTheory_TriBasis_led_tri
import Theorems.hex_83.hex_41.Thm_GlobalTheory_TriBasis_bij
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_81.hex_4a.Thm_GlobalTheory_ExpImage_Lifts_mul
import Theorems.hex_b6.hex_88.Thm_GlobalTheory_ExpImage_Solv_mul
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.TriBasis
variable {σ : Type} {R : Type} [CommRing R]
namespace GlobalTheory.TriBasis
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] (t : ℕ → MvPolynomial ℕ R), (∀ i, ∃ (v : Rˣ) (a b : MvPolynomial ℕ R), a ∈ MvPolynomial.supported R (Set.Iio i) ∧ b ∈ MvPolynomial.supported R (Set.Iio i) ∧ t i = MvPolynomial.C (v : R) * MvPolynomial.X i ^ l + a * MvPolynomial.X i + b) → LinearIndependent R (fun x : Digits l × (ℕ →₀ ℕ) => MvPolynomial.monomial x.1.1 (1 : R) * x.2.prod fun i n => t i ^ n) ∧ Submodule.span R (Set.range fun x : Digits l × (ℕ →₀ ℕ) => MvPolynomial.monomial x.1.1 (1 : R) * x.2.prod fun i n => t i ^ n) = ⊤ := by
  intro l hlp R _ t ht
  classical
  choose v a b ha hb hteq using ht
  have hl : 2 ≤ l := hlp.out.two_le
  set F : Digits l × (ℕ →₀ ℕ) → MvPolynomial ℕ R :=
    fun x => MvPolynomial.monomial x.1.1 (1 : R) * x.2.prod fun i n => t i ^ n with hF
  have hLed : ∀ x : Digits l × (ℕ →₀ ℕ), Led revLex (F x) (x.1.1 + l • x.2) := by
    intro x
    refine (Led.monomial revLex x.1.1).mul ?_
    have ht' : ∀ i, Led revLex (t i ^ x.2 i) (x.2 i • Finsupp.single i l) := fun i => by
      rw [hteq i]
      exact (led_tri hl i (v i) (ha i) (hb i)).pow _
    have hsum : (∑ i ∈ x.2.support, x.2 i • Finsupp.single i l) = l • x.2 := by
      ext j
      rw [Finsupp.finsetSum_apply]
      by_cases hj : j ∈ x.2.support
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro k _ hk
          simp [hk]
        · intro h
          exact absurd hj h
      · rw [Finset.sum_eq_zero]
        · have h0 : x.2 j = 0 := by simpa using hj
          simp [h0]
        · intro k hk
          have hkj : k ≠ j := fun e => hj (e ▸ hk)
          simp [hkj]
    rw [Finsupp.prod, ← hsum]
    exact Led.prod x.2.support ht'
  constructor
  · rw [linearIndependent_iff']
    intro s g hg i0 hi0s
    by_contra hi0
    have hs' : (s.filter fun x => g x ≠ 0).Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0s, hi0⟩⟩
    obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image _
      (fun x : Digits l × (ℕ →₀ ℕ) => revLex.toSyn (x.1.1 + l • x.2)) hs'
    rw [Finset.mem_filter] at hx
    have hc := congrArg (MvPolynomial.coeff (x.1.1 + l • x.2)) hg
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single x] at hc
    · rw [MvPolynomial.coeff_smul, smul_eq_mul] at hc
      obtain ⟨hu, _⟩ := hLed x
      exact hx.2 ((hu.mul_left_eq_zero).1 hc)
    · intro y hy hyx
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hgy : g y = 0
      · rw [hgy, zero_mul]
      · have hle := hxmax y (Finset.mem_filter.2 ⟨hy, hgy⟩)
        have hne : y.1.1 + l • y.2 ≠ x.1.1 + l • x.2 := fun e => hyx ((bij l).1 e)
        have hlt : revLex.toSyn (y.1.1 + l • y.2) < revLex.toSyn (x.1.1 + l • x.2) :=
          lt_of_le_of_ne hle (fun e => hne (revLex.toSyn.injective e))
        obtain ⟨_, hdeg⟩ := hLed y
        rw [MonomialOrder.coeff_eq_zero_of_lt (lt_of_le_of_lt hdeg hlt), mul_zero]
    · intro h
      exact absurd hx.1 h
  · rw [Submodule.eq_top_iff']
    have key : ∀ s : revLex.syn, ∀ q : MvPolynomial ℕ R,
        revLex.toSyn (revLex.degree q) = s → q ∈ Submodule.span R (Set.range F) := by
      intro s
      induction s using WellFoundedLT.induction with
      | ind s ih =>
        intro q hq
        obtain ⟨x, hx⟩ := (bij l).2 (revLex.degree q)
        have hx' : x.1.1 + l • x.2 = revLex.degree q := hx
        obtain ⟨hu, hdeg⟩ := hLed x
        rw [hx'] at hu hdeg
        have hmem : (q.coeff (revLex.degree q) * ↑hu.unit⁻¹) • F x ∈ Submodule.span R (Set.range F) :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
        have hrest : q - (q.coeff (revLex.degree q) * ↑hu.unit⁻¹) • F x ∈
            Submodule.span R (Set.range F) := by
          by_cases h0 : q - (q.coeff (revLex.degree q) * ↑hu.unit⁻¹) • F x = 0
          · rw [h0]
            exact Submodule.zero_mem _
          · refine ih _ ?_ _ rfl
            rw [← hq]
            have hle : revLex.toSyn (revLex.degree (q - (q.coeff (revLex.degree q) * ↑hu.unit⁻¹) • F x))
                ≤ revLex.toSyn (revLex.degree q) :=
              le_trans MonomialOrder.degree_sub_le
                (sup_le le_rfl (le_trans MonomialOrder.degree_smul_le hdeg))
            refine lt_of_le_of_ne hle (fun e => ?_)
            have e' := revLex.toSyn.injective e
            have hz : (q - (q.coeff (revLex.degree q) * ↑hu.unit⁻¹) • F x).coeff (revLex.degree q) = 0 := by
              rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc,
                hu.val_inv_mul, mul_one, sub_self]
            exact (MonomialOrder.coeff_degree_ne_zero_iff.2 h0) (by rw [e']; exact hz)
        have h := Submodule.add_mem _ hrest hmem
        rwa [sub_add_cancel] at h
    intro q
    exact key _ q rfl
end GlobalTheory.TriBasis
