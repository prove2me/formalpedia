-- Prove2me | solution 1 for GlobalTheory.IsogConst.tri_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:07.515019+00:00
-- url     : https://prove2.me/submissions/ddd629d0-8473-4dd3-95e8-238b450e784e

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_d8.hex_50.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_HasSecondLogDeriv
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open GlobalTheory GlobalTheory.IsogConst
open PowerSeries
open Polynomial
namespace GlobalTheory.IsogConst
theorem _root_.solution (n : ℕ) (b : ℕ → ℕ → ℂ) (hb : ∀ i k, b i k ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (hb0 : ∀ i, b i 0 = 1) (q : ℕ → ℂ) (t : ℂ)
    (h : ∀ k ≤ n + 1, t ^ k / (k.factorial : ℂ) =
      ∑ i ∈ Finset.range (n + 1), q i * (if i ≤ k then b i (k - i) else 0)) :
    t ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
  let V : ℕ → Submodule Formalism.MainNotions.TaylorLogMetric.Qbar ℂ := fun k => (degreeLE Formalism.MainNotions.TaylorLogMetric.Qbar (k : WithBot ℕ)).map (aeval t).toLinearMap
  have mono : ∀ j k, j ≤ k → V j ≤ V k := fun j k hjk =>
    Submodule.map_mono (degreeLE_mono (by exact_mod_cast hjk))
  have tpow : ∀ k, t ^ k ∈ V k := fun k =>
    Submodule.mem_map.2 ⟨Polynomial.X ^ k, mem_degreeLE.2 (degree_X_pow_le k), by simp⟩
  have smulc : ∀ {x : ℂ} {k : ℕ}, x ∈ V k → ∀ {c : ℂ}, c ∈ Formalism.MainNotions.TaylorLogMetric.Qbar → c * x ∈ V k := by
    intro x k hx c hc
    have e : c * x = ((⟨c, hc⟩ : Formalism.MainNotions.TaylorLogMetric.Qbar) • x) := rfl
    rw [e]; exact Submodule.smul_mem _ _ hx
  have hsum : ∀ k, k ≤ n + 1 → ∑ i ∈ Finset.range (n + 1), q i * (if i ≤ k then b i (k - i) else 0)
      = ∑ i ∈ Finset.range (min (k + 1) (n + 1)), q i * b i (k - i) := by
    intro k _
    have hsub : Finset.range (min (k + 1) (n + 1)) ⊆ Finset.range (n + 1) :=
      Finset.range_subset_range.2 (min_le_right _ _)
    rw [← Finset.sum_subset hsub (f := fun i => q i * (if i ≤ k then b i (k - i) else 0))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [if_pos (by omega)]
    · intro i hi hni
      simp only [Finset.mem_range] at hi hni
      rw [if_neg (by omega), mul_zero]
  have key : ∀ k, k ≤ n → q k ∈ V k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hk' := h k (by omega)
      rw [hsum k (by omega), show min (k + 1) (n + 1) = k + 1 by omega, Finset.sum_range_succ, Nat.sub_self,
        hb0, mul_one, div_eq_inv_mul] at hk'
      have e : q k = ((k.factorial : ℂ))⁻¹ * t ^ k - ∑ i ∈ Finset.range k, q i * b i (k - i) := by
        linear_combination (-1 : ℂ) * hk'
      rw [e]
      refine sub_mem (smulc (tpow k) (inv_mem (natCast_mem _ _))) (sum_mem fun i hi => ?_)
      simp only [Finset.mem_range] at hi
      rw [mul_comm]
      exact smulc (mono i k (by omega) (ih i hi (by omega))) (hb i _)
  have hl := h (n + 1) le_rfl
  rw [hsum (n + 1) le_rfl, show min (n + 1 + 1) (n + 1) = n + 1 by omega] at hl
  have hmem : t ^ (n + 1) ∈ V n := by
    have e : t ^ (n + 1) = (((n + 1).factorial : ℕ) : ℂ) * ∑ i ∈ Finset.range (n + 1), q i * b i (n + 1 - i) := by
      have hf : (((n + 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [← hl]; field_simp
    rw [e]
    refine smulc (sum_mem fun i hi => ?_) (natCast_mem _ _)
    simp only [Finset.mem_range] at hi
    rw [mul_comm]
    exact smulc (mono i n (by omega) (key i (by omega))) (hb i _)
  obtain ⟨p, hp, hpt⟩ := Submodule.mem_map.1 hmem
  have hpd : p.degree ≤ n := mem_degreeLE.1 hp
  have hP : (Polynomial.X ^ (n + 1) - p : Formalism.MainNotions.TaylorLogMetric.Qbar[X]) ≠ 0 := by
    intro h0
    have e : (Polynomial.X ^ (n + 1) : Formalism.MainNotions.TaylorLogMetric.Qbar[X]) = p := sub_eq_zero.1 h0
    have h1 : (Polynomial.X ^ (n + 1) : Formalism.MainNotions.TaylorLogMetric.Qbar[X]).degree = ((n + 1 : ℕ) : WithBot ℕ) := degree_X_pow (n + 1)
    rw [e] at h1
    rw [h1] at hpd
    have : ((n + 1 : ℕ) : WithBot ℕ) ≤ (n : WithBot ℕ) := hpd
    norm_cast at this
    omega
  have halg : IsAlgebraic Formalism.MainNotions.TaylorLogMetric.Qbar t := ⟨Polynomial.X ^ (n + 1) - p, hP, by
    rw [map_sub, map_pow, aeval_X]
    have : (aeval t) p = t ^ (n + 1) := hpt
    rw [this, sub_self]⟩
  exact mem_algebraicClosure_iff.2
    (@IsAlgebraic.restrictScalars ℚ Formalism.MainNotions.TaylorLogMetric.Qbar ℂ _ _ _ _ _ _ _ _ (algebraicClosure.isAlgebraic ℚ ℂ) t halg)
end GlobalTheory.IsogConst
