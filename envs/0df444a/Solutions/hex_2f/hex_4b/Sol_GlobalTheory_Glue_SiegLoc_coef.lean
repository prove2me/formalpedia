-- Prove2me | solution 1 for GlobalTheory.Glue.SiegLoc.coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:27:23.641455+00:00
-- url     : https://prove2.me/submissions/32c4b86c-3751-4638-9751-f61fc9d43c2d

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDlog
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficientsStatement
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpOfPow
import Definitions.hex_c2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogCoordsUnitValueTwoVariableIntegralExpansion
import Theorems.hex_eb.hex_fa.Thm_P2M_GlobalTheory_Glue_SiegLoc_deriv_sum__51b61d8259a2
import Theorems.hex_11.hex_fb.Thm_GlobalTheory_K5_DlogCoef_smul_mk
import Theorems.hex_16.hex_6c.Thm_GlobalTheory_K5_DlogUniq_derivative_cyclotomic_mul
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_K5_DlogUniq_exists_derivation
import Theorems.hex_89.hex_10.Thm_GlobalTheory_K5_DlogUniq_isUnit_xn
import Theorems.hex_ba.hex_c2.Thm_GlobalTheory_K5_DlogUniq_isUnit_yn
import Theorems.hex_e0.hex_f1.Thm_GlobalTheory_K5_DlogUniq_natCast_pow_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.SiegLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
open Polynomial GlobalTheory.K5.DlogCoef GlobalTheory.K5.DlogUniq
namespace GlobalTheory.Glue.SiegLoc
theorem _root_.solution {N M : ℕ} (m : ℕ) (a : Fin N → Fin M → O0 p) (w α β : On p (m + 1))
    (hsum : w = ∑ i : Fin N, ∑ j : Fin M,
      algebraMap (O0 p) (On p (m + 1)) (a i j) * xn p (m + 1) ^ (i : ℕ) * yn p (m + 1) ^ (j : ℕ))
    (h : IsDlog p (m + 1) w α β) :
    w * α - ∑ i : Fin N, ∑ j : Fin M, ((j : ℕ) : On p (m + 1)) * algebraMap (O0 p) (On p (m + 1)) (a i j) *
        xn p (m + 1) ^ (i : ℕ) * yn p (m + 1) ^ (j : ℕ) ∈ Ideal.span {(p : On p (m + 1)) ^ (m + 1)} ∧
    (w * β - ∑ i : Fin N, ∑ j : Fin M, ((i : ℕ) : On p (m + 1)) * algebraMap (O0 p) (On p (m + 1)) (a i j) *
        xn p (m + 1) ^ (i : ℕ) * yn p (m + 1) ^ (j : ℕ)) * (xn p (m + 1) ^ (p ^ m) - 1) ∈
      Ideal.span {(p : On p (m + 1)) ^ (m + 1)} := by
  have hxy : IsUnit (xn p (m + 1) * yn p (m + 1)) := (isUnit_xn p m).mul (isUnit_yn p (m + 1))
  constructor
  · obtain ⟨D, hx, hy⟩ := exists_derivation (cyclotomic (p ^ (m + 1)) (O0 p)) (p ^ (m + 1)) (qO p)
      (towerIdeal p (m + 1)) rfl (On p (m + 1) ⧸ Ideal.span {(p : On p (m + 1)) ^ (m + 1)}) 0
      (Ideal.Quotient.mk _ (yn p (m + 1))) (mul_zero _) (by
        have h0 := natCast_pow_quot (A := On p (m + 1)) p (m + 1)
        rw [mul_one] at h0
        rw [h0, zero_mul])
    change D (xn p (m + 1)) = 0 at hx
    change D (yn p (m + 1)) = _ at hy
    have hx' : D (xn p (m + 1)) = Ideal.Quotient.mk _ (0 * xn p (m + 1)) := by
      rw [zero_mul, map_zero]; exact hx
    have hy' : D (yn p (m + 1)) = Ideal.Quotient.mk _ (1 * yn p (m + 1)) := by
      rw [one_mul]; exact hy
    have hDw := deriv_sum' _ D 0 1 hx' hy' a
    rw [← hsum] at hDw
    simp only [mul_zero, zero_add, mul_one] at hDw
    have e2 := congrArg D.liftKaehlerDifferential h
    simp only [map_add, map_smul, Derivation.liftKaehlerDifferential_comp_D] at e2
    rw [hDw, hx', hy', smul_mk, smul_mk, smul_mk, ← map_add, Ideal.Quotient.eq] at e2
    refine (Ideal.unit_mul_mem_iff_mem _ hxy).1 ?_
    convert (Ideal.neg_mem_iff _).2 e2 using 1
    ring
  · obtain ⟨D, hx, hy⟩ := exists_derivation (cyclotomic (p ^ (m + 1)) (O0 p)) (p ^ (m + 1)) (qO p)
      (towerIdeal p (m + 1)) rfl
      (On p (m + 1) ⧸ Ideal.span {aeval (xn p (m + 1)) (derivative (cyclotomic (p ^ (m + 1)) (O0 p)))})
      (Ideal.Quotient.mk _ (xn p (m + 1))) 0 (by
        rw [Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) (mul_zero _)
    change D (xn p (m + 1)) = _ at hx
    change D (yn p (m + 1)) = 0 at hy
    have hx' : D (xn p (m + 1)) = Ideal.Quotient.mk _ (1 * xn p (m + 1)) := by
      rw [one_mul]; exact hx
    have hy' : D (yn p (m + 1)) = Ideal.Quotient.mk _ (0 * yn p (m + 1)) := by
      rw [zero_mul, map_zero]; exact hy
    have hDw := deriv_sum' _ D 1 0 hx' hy' a
    rw [← hsum] at hDw
    simp only [mul_zero, mul_one, add_zero] at hDw
    have e2 := congrArg D.liftKaehlerDifferential h
    simp only [map_add, map_smul, Derivation.liftKaehlerDifferential_comp_D] at e2
    rw [hDw, hx', hy', smul_mk, smul_mk, smul_mk, ← map_add, Ideal.Quotient.eq] at e2
    have e3 : (xn p (m + 1) * yn p (m + 1)) * (w * β - ∑ i : Fin N,
        ∑ j : Fin M, ((i : ℕ) : On p (m + 1)) * algebraMap (O0 p) (On p (m + 1)) (a i j) *
          xn p (m + 1) ^ (i : ℕ) * yn p (m + 1) ^ (j : ℕ)) ∈
        Ideal.span {aeval (xn p (m + 1)) (derivative (cyclotomic (p ^ (m + 1)) (O0 p)))} := by
      convert (Ideal.neg_mem_iff _).2 e2 using 1
      ring
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((Ideal.unit_mul_mem_iff_mem _ hxy).1 e3)
    rw [← hc, mul_assoc, derivative_cyclotomic_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
end GlobalTheory.Glue.SiegLoc
