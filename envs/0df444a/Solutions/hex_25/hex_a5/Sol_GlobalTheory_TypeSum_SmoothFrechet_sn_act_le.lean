-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.sn_act_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:18:45.462478+00:00
-- url     : https://prove2.me/submissions/1e7fbdbe-d6c1-4dde-ba5e-68fb9d362797

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_51.hex_d0.Thm_GlobalTheory_TypeSum_SmoothFrechet_der_act
import Theorems.hex_9d.hex_73.Thm_GlobalTheory_TypeSum_SmoothFrechet_sn_succ
import Theorems.hex_1b.hex_c1.Thm_GlobalTheory_TypeSum_SmoothFrechet_exists_sz_le
import Theorems.hex_c8.hex_8b.Thm_GlobalTheory_TypeSum_SmoothFrechet_sn_der_le
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_TypeSum_hs_inv
import Theorems.hex_0a.hex_2f.Thm_GlobalTheory_TypeSum_hs_nonneg
import Theorems.hex_64.hex_f0.Thm_GlobalTheory_TypeSum_one_add_hs_mul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (h : ModRep ε ρ) (hb : ∀ X : lie (Jm ε), ∑ j, φ j X • b j = X) (k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (g : Mx n) (hg : g ∈ UJset ε) (v : Fam ε ρ),
      sn ρ b k (act h hg v) ≤ C * (1 + hs g) ^ N * sn ρ b k v := by
  induction k with
  | zero =>
    obtain ⟨C, N, hC⟩ := h.2.2
    refine ⟨|C|, N, abs_nonneg _, fun g hg v => ((ρ g).le_opNorm _).trans ?_⟩
    have := hs_nonneg g
    exact mul_le_mul_of_nonneg_right ((hC g hg).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (norm_nonneg _)
  | succ k ih =>
    obtain ⟨C, N, hC, ih⟩ := ih
    obtain ⟨A, hA, hsz⟩ := exists_sz_le φ
    refine ⟨∑ j, C * (A * (1 + hs (b j : Mx n))), N + 2,
      Finset.sum_nonneg fun j _ => by have := hs_nonneg (b j : Mx n); positivity, fun g hg v => ?_⟩
    rw [sn_succ, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hg0 := hs_nonneg g
    have h1 : 1 + hs (adInv hg (b j) : Mx n) ≤ (1 + hs g) * (1 + hs (b j : Mx n)) * (1 + hs g) := by
      refine (one_add_hs_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [← hs_inv hg]
      exact one_add_hs_mul_le _ _
    rw [der_act]
    refine (ih g hg _).trans ((mul_le_mul_of_nonneg_left ((sn_der_le hb k _ v).trans
      (mul_le_mul_of_nonneg_right ((hsz _).trans (mul_le_mul_of_nonneg_left h1 hA)) (apply_nonneg _ _)))
      (by positivity)).trans_eq ?_)
    ring
end GlobalTheory.TypeSum.SmoothFrechet
