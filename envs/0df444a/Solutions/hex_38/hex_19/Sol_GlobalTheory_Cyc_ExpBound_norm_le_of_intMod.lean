-- Prove2me | solution 1 for GlobalTheory.Cyc.ExpBound.norm_le_of_intMod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:37:53.830732+00:00
-- url     : https://prove2.me/submissions/6394e1dc-3ebf-4711-bb48-c60335ed352a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_a1.hex_09.Def_ReciprocityTheory_DualLattices_AinfFacts
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_0a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundary
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_88.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDualExponentialLeOfAinfValued
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_BdRQuot_exists_t_pow
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_BdRQuot_mul_mem_zero
import Theorems.hex_ba.hex_d6.Thm_GlobalTheory_BdRQuot_pow_mem_Fil
import Theorems.hex_f7.hex_43.Thm_GlobalTheory_Cyc_ExpBound_act_mem
import Theorems.hex_ed.hex_21.Thm_GlobalTheory_Cyc_ExpBound_act_zeta
import Theorems.hex_ee.hex_ed.Thm_GlobalTheory_Cyc_ExpBound_graded
import Theorems.hex_77.hex_19.Thm_GlobalTheory_Cyc_ExpBound_iterate
import Theorems.hex_19.hex_60.Thm_GlobalTheory_Cyc_ExpBound_norm_le_of_log
import Theorems.hex_79.hex_f5.Thm_GlobalTheory_Cyc_ExpBound_norm_zeta
import Theorems.hex_ae.hex_d2.Thm_GlobalTheory_Cyc_ExpBound_om_mem
import Theorems.hex_fb.hex_51.Thm_GlobalTheory_Cyc_ExpBound_q_mem
import Theorems.hex_8c.hex_51.Thm_GlobalTheory_Cyc_ExpBound_sum_val
import Theorems.hex_34.hex_f5.Thm_GlobalTheory_Cyc_ExpBound_t_mem
import Theorems.hex_be.hex_ee.Thm_GlobalTheory_Cyc_ExpBound_theta_q
import Theorems.hex_ee.hex_14.Thm_GlobalTheory_Cyc_ExpBound_theta_sub
import Theorems.hex_dd.hex_05.Thm_GlobalTheory_Cyc_ExpBound_twistedCoboundary_t_pow_mul
import Theorems.hex_2f.hex_60.Thm_GlobalTheory_Cyc_ExpBound_zeta_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.Cyc.TwistKill GlobalTheory.BdRQuot
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ExpBound
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
theorem solution (T : LocTied l P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s) (e : ℕ)
    (α : Om l) (hα : α ∈ Ks K s)
    (H : IntMod AI (Gj K s) e 0 (fun σ => algebraMap ℚ_[l] P.R.BdR (logZl l (P.χQ σ : ℚ_[l])) *
      (algebraMap (Om l) P.R.BdR α * P.ιB P.tB ^ e))) :
    ‖α‖ ≤ (l : ℝ) ^ (((e * (s + 1) + padicValNat l e.factorial + 1 + s : ℕ) : ℝ) +
      (e : ℝ) / ((l : ℝ) - 1)) := by
  set J := GlobalTheory.ThetaTie.thetaL T
  have hG := iterate T K hs (e := e) (fun σ => algebraMap ℚ_[l] P.R.BdR (logZl l (P.χQ σ : ℚ_[l])) *
    (algebraMap (Om l) P.R.BdR α * P.ιB P.tB ^ e))
    (fun σ => mul_mem_zero (q_mem _) (mul_mem_zero (om_mem _)
      (by simpa using pow_mem_Fil (t_mem (P := P)) e)))
    H e le_rfl
  have hsum : ∑ k ∈ Finset.range e, (1 + s + padicValInt l ((k : ℤ) - e)) =
      e * (s + 1) + padicValNat l e.factorial := by
    rw [Finset.sum_add_distrib, sum_val, Finset.sum_const, Finset.card_range, smul_eq_mul,
      add_comm 1 s]
  rw [hsum] at hG
  generalize e * (s + 1) + padicValNat l e.factorial = n at hG ⊢
  obtain ⟨c, hc, H2⟩ := hG
  obtain ⟨y, hy, rfl⟩ := exists_t_pow J 0 e c (by rwa [zero_add])
  have key := norm_le_of_log (act := AI.actC) ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K hs
    ((P.ζQ 1 - 1) ^ e * ((l : Om l) ^ n * α))
    (mul_mem (pow_mem (sub_mem (zeta_mem K hs.1) (one_mem _)) _)
      (mul_mem (pow_mem (natCast_mem _ l) _) hα))
    ((((AI.ζ 1 : OC l) : PadicComplex l) - 1) ^ e * J.θ y)
    (fun σ hσ => by
      obtain ⟨a, ha⟩ := H2 σ hσ
      have hm := mul_mem_zero (q_mem (P := P) (logZl l (P.χQ σ : ℚ_[l])))
        (om_mem ((l : Om l) ^ n * α))
      have hm2 := sub_mem (act_mem σ hy) hy
      have h2 := graded T J e (add_mem hm hm2) a (by
        rw [twistedCoboundary_t_pow_mul] at ha
        convert ha using 1
        simp only [sub_self, zpow_zero, Units.val_one, map_one, map_mul, map_pow, map_natCast]
        ring)
      rw [J.θ_add _ hm _ hm2, theta_sub J (act_mem σ hy) hy, J.θ_mul _ (q_mem _) _ (om_mem _),
        theta_q, J.θ_Om, J.θ_act _ _ hy] at h2
      rw [map_mul, map_pow, map_sub, map_one, act_zeta K hs.1 hσ]
      convert h2 using 2
      rw [AI.ζ_eq]
      have e1 : (((P.ζQ 1 - 1) ^ e * ((l : Om l) ^ n * α) : Om l) : PadicComplex l) =
          (((P.ζQ 1 : Om l) : PadicComplex l) - 1) ^ e *
            (((l : Om l) ^ n * α : Om l) : PadicComplex l) := by
        have e0 : ∀ x : Om l, (x : PadicComplex l) = algebraMap (Om l) (PadicComplex l) x :=
          fun _ => rfl
        rw [e0, e0, e0, map_mul, map_pow, map_sub, map_one]
      rw [e1]
      ring)
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hnl : ‖(l : Om l) ^ n‖ = (l : ℝ) ^ (-(n : ℝ)) := by
    rw [← map_natCast (algebraMap ℚ_[l] (Om l)), ← map_pow, PadicAlgCl.norm_extends,
      Padic.norm_p_pow, ← Real.rpow_intCast]
    simp
  rw [norm_mul, norm_mul, norm_pow, norm_zeta, hnl, ← Real.rpow_natCast, ← Real.rpow_mul hl.le,
    ← mul_assoc, ← Real.rpow_add hl, ← le_div_iff₀' (Real.rpow_pos_of_pos hl _),
    ← Real.rpow_natCast, ← Real.rpow_sub hl] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring
