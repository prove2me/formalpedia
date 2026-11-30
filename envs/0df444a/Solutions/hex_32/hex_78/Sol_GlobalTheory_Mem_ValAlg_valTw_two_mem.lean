-- Prove2me | solution 1 for GlobalTheory.Mem.ValAlg.valTw_two_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:24:09.784937+00:00
-- url     : https://prove2.me/submissions/95ae7f07-6953-4e09-addd-4697dec852bc

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_b8.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevelStatement
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicHeckeCharValuesInNumberField
import Theorems.hex_60.hex_51.Thm_GlobalTheory_Mem_ValAlg_prod_rule_two
import Theorems.hex_30.hex_4c.Thm_GlobalTheory_Mem_ValAlg_absNorm_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr Classical
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ValAlg
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.Mem.ValAlg
theorem _root_.solution (hL : IsTotallyComplex L) {I : Type} [Fintype I] (φ : I → L →+* ℂ)
    (hφ : Function.Bijective fun i => InfinitePlace.mk (φ i)) (χ : HChar L) (n : I → ℤ) (r : ℤ)
    (hinf : χ.HasInf φ n) (hev : ∀ i, Even (n i - r))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (hS : ∀ v, v ∉ S → χ.UnrAt v)
    (M : IntermediateField ℚ ℂ) (hM : ∀ (f : L →+* ℂ) (x : L), f x ∈ M)
    (hM' : ∀ w ∈ S, ∀ (a : 𝓞 L) (ha : a ≠ 0), a ∉ w.asIdeal → ((χ.locK w (uOf a ha) : ℂˣ) : ℂ) ∈ M)
    (v v' : HeightOneSpectrum (𝓞 L)) (hv : v ∉ S) (hv' : v' ∉ S) (j : ℕ) (a : 𝓞 L)
    (h : Ideal.span {a} = v.asIdeal * v'.asIdeal ^ j) :
    χ.valTw ((r : ℝ) / 2) v * χ.valTw ((r : ℝ) / 2) v' ^ j ∈ M := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero v.ne_bot (pow_ne_zero j v'.ne_bot) (by rw [← h]; simp)
  have hw : ∀ w ∈ S, a ∉ w.asIdeal := by
    intro w hw hmem
    have h1 : w.asIdeal ∣ v.asIdeal * v'.asIdeal ^ j := by
      rw [← h, Ideal.dvd_span_singleton]; exact hmem
    have h2 : ∀ u : HeightOneSpectrum (𝓞 L), w.asIdeal ∣ u.asIdeal → u = w := fun u hu =>
      HeightOneSpectrum.ext (u.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hu))
    rcases w.prime.dvd_or_dvd h1 with h3 | h3
    · exact hv (h2 v h3 ▸ hw)
    · exact hv' (h2 v' (w.prime.dvd_of_dvd_pow h3) ▸ hw)
  have hp := congrArg (Units.val : ℂˣ → ℂ) (prod_rule_two χ S hS v v' hv hv' j a ha h)
  rw [Units.val_mul, Units.val_mul, hinf, Units.val_one, Units.val_mul, Units.val_pow_eq_pow_val] at hp
  have hloc : ((∏ w ∈ S, χ.locK w (uOf a ha) : ℂˣ) : ℂ) ∈ M := by
    rw [Units.coe_prod]
    exact prod_mem fun w hwS => hM' w hwS a ha (hw w hwS)
  set k : L := algebraMap (𝓞 L) L a with hk
  have hk' : ((uOf a ha : Lˣ) : L) = k := rfl
  rw [hk'] at hp
  have hk0 : k ≠ 0 := by rw [← hk']; exact Units.ne_zero _
  have hN := absNorm_eq hL φ hφ a
  rw [h, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, ← hk] at hN
  have hpow : ∀ m : ℕ, (m : ℂ) ^ (-(((r : ℝ) / 2 : ℝ) : ℂ)) = (((m : ℝ) ^ (-((r : ℝ) / 2)) : ℝ) : ℂ) := by
    intro m
    rw [Complex.ofReal_cpow (Nat.cast_nonneg m), Complex.ofReal_natCast, Complex.ofReal_neg]
  have hreal : ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ (-((r : ℝ) / 2)) *
      (((Ideal.absNorm v'.asIdeal : ℕ) : ℝ) ^ (-((r : ℝ) / 2))) ^ j = (∏ i, ‖φ i k‖) ^ (-r) := by
    have h0 : 0 ≤ ∏ i, ‖φ i k‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    rw [Real.rpow_pow_comm (Nat.cast_nonneg _), ← Real.mul_rpow (Nat.cast_nonneg _) (by positivity), hN,
      ← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_intCast]
    congr 1
    push_cast
    ring
  have hc : χ.valTw ((r : ℝ) / 2) v * χ.valTw ((r : ℝ) / 2) v' ^ j =
      ((χ.val v : ℂˣ) : ℂ) * ((χ.val v' : ℂˣ) : ℂ) ^ j * ∏ i, ((‖φ i k‖ : ℝ) : ℂ) ^ (-r) := by
    unfold HChar.valTw
    rw [hpow, hpow, mul_pow, mul_mul_mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul, hreal, Finset.prod_zpow,
      Complex.ofReal_zpow, Complex.ofReal_prod]
  rw [hc, eq_inv_of_mul_eq_one_right hp, mul_inv, mul_right_comm]
  refine mul_mem ?_ (inv_mem hloc)
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine prod_mem fun i _ => ?_
  obtain ⟨m, hm⟩ := hev i
  have hz : φ i k ≠ 0 := (map_ne_zero _).2 hk0
  have hz' : ((‖φ i k‖ : ℝ) : ℂ) ≠ 0 := by simpa using hk0
  have hsq : ((‖φ i k‖ : ℝ) : ℂ) * ((‖φ i k‖ : ℝ) : ℂ) ∈ M := by
    rw [← sq, ← Complex.mul_conj']
    exact mul_mem (hM _ _) (hM ((starRingEnd ℂ).comp (φ i)) k)
  have e : ((φ i k / ((‖φ i k‖ : ℝ) : ℂ)) ^ n i)⁻¹ * ((‖φ i k‖ : ℝ) : ℂ) ^ (-r) =
      (φ i k ^ n i)⁻¹ * (((‖φ i k‖ : ℝ) : ℂ) * ((‖φ i k‖ : ℝ) : ℂ)) ^ m := by
    rw [mul_zpow, ← zpow_add₀ hz', ← hm, sub_eq_add_neg, zpow_add₀ hz', div_zpow, inv_div, div_eq_mul_inv]
    ring
  rw [e]
  exact mul_mem (inv_mem (zpow_mem (hM _ _) _)) (zpow_mem hsq _)
end GlobalTheory.Mem.ValAlg
