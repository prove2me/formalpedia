-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.exists_eq_gammaPi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:04:51.719943+00:00
-- url     : https://prove2.me/submissions/d2cf76af-8dce-4617-a753-fb709930bf17

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_7a.hex_06.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittOverInt_iff
import Theorems.hex_46.hex_10.Thm_GroundTheory_PAdicHodge_ExtRobba_tmul_mem_gammaInt
import Theorems.hex_5e.hex_cb.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPi_eq
import Theorems.hex_79.hex_f9.Thm_GroundTheory_PAdicHodge_ExtRobba_wittOver_equiv_natCast
import Theorems.hex_f6.hex_1c.Thm_GroundTheory_PAdicHodge_ExtRobba_mul_natCast_tmul
import Theorems.hex_12.hex_12.Thm_GroundTheory_PAdicHodge_ExtRobba_eq_sum_tmul
import Theorems.hex_44.hex_5c.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaRed_eq_coeff
import Theorems.hex_3b.hex_bc.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_gammaInt_iff
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_76.hex_4e.Thm_GroundTheory_PAdicHodge_ramIdx_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution {x : Gamma p ι} (hx : gammaRed p ι x = 0) :
    ∃ y, x = gammaPi p ι ϖ * y ∧
      ((∀ a, ‖ι a‖ ≤ 1) → x ∈ gammaInt p ι → y ∈ gammaInt p ι) := by
  obtain ⟨u, hu⟩ := exists_unit_natCast_prime_eq p hϖ
  have he := ramIdx_pos p hϖ
  set c := (gammaBasis p ι hϖ).repr x with hc_def
  have hc0 : (WittOver.equiv p ι (c (fin0 p hϖ))).coeff 0 = 0 := by
    rw [← gammaRed_eq_coeff p ι hϖ]; exact hx

  obtain ⟨v, hv⟩ := mem_span_singleton'.1 ((mem_span_p_iff_coeff_zero_eq_zero _).2 hc0)
  have hvint : c (fin0 p hϖ) ∈ wittOverInt p ι → (WittOver.equiv p ι).symm v ∈ wittOverInt p ι := by
    intro hint
    rw [mem_wittOverInt_iff] at hint ⊢
    intro n
    have h1 := hint (n + 1)
    rw [← hv, mul_charP_coeff_succ, norm_pow] at h1
    rw [RingEquiv.apply_symm_apply]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1
  set y0 : Gamma p ι := (WittOver.equiv p ι).symm v ⊗ₜ (ϖ ^ (ramIdx p hϖ - 1) * u)
  set yj : Fin (ramIdx p hϖ) → Gamma p ι := fun j =>
    if (j : ℕ) = 0 then y0 else c j ⊗ₜ (ϖ ^ ((j : ℕ) - 1))
  have hterm : ∀ j, c j ⊗ₜ (ϖ ^ (j : ℕ)) = gammaPi p ι ϖ * yj j := by
    intro j
    by_cases hj : (j : ℕ) = 0
    · have hj' : j = fin0 p hϖ := Fin.ext hj
      have hcv : c j = (WittOver.equiv p ι).symm v * (p : WittOver p ι) := by
        rw [hj']
        apply (WittOver.equiv p ι).injective
        rw [map_mul, RingEquiv.apply_symm_apply, wittOver_equiv_natCast, ← hv]
      simp only [yj, if_pos hj, y0, gammaPi_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hcv, hj, pow_zero, mul_natCast_tmul, mul_one, hu]
      congr 1
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he]
    · simp only [yj, if_neg hj, gammaPi_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj)]
  refine ⟨∑ j, yj j, ?_, ?_⟩
  · conv_lhs => rw [eq_sum_tmul p ι hϖ x]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  · intro hι hxint
    have hci := (mem_gammaInt_iff p ι hϖ hι).1 hxint
    refine Subring.sum_mem _ fun j _ => ?_
    by_cases hj : (j : ℕ) = 0
    · simp only [yj, if_pos hj, y0]
      exact tmul_mem_gammaInt p ι (hvint (hci _)) _
    · simp only [yj, if_neg hj]
      exact tmul_mem_gammaInt p ι (hci j) _
end GroundTheory.PAdicHodge.ExtRobba
