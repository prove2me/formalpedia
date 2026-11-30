-- Prove2me | solution 1 for Formalism.L2.Th1.D.GaussNormEstimates.exists_root_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:00:30.578239+00:00
-- url     : https://prove2.me/submissions/5825dc80-211e-46b1-987c-5c6824730863

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_6e.Thm_Formalism_L2_Th1_D_kurRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates
variable {l : ℕ} [hl : Fact l.Prime]
namespace Formalism.L2.Th1.D.GaussNormEstimates
theorem _root_.solution (r : ℂ_[l]) (h : ‖r ^ (l ^ 2 - 1) - 1‖ < 1) :
    ∃ η : ℂ_[l], η ^ (l ^ 2 - 1) = 1 ∧ ‖r - η‖ < 1 := by
  have hl2 : 2 ≤ l := hl.out.two_le
  have hpos : 0 < l ^ 2 - 1 := by
    have : 2 ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hl2 2
    omega
  have hnd : ¬ l ∣ l ^ 2 - 1 := by
    intro hd
    have h1 : l ∣ l ^ 2 := dvd_pow_self l (by norm_num)
    have h2 : l ∣ 1 := by
      have := (Nat.dvd_sub h1 hd)
      rwa [Nat.sub_sub_self (by omega)] at this
    exact hl.out.one_lt.ne' (Nat.dvd_one.1 h2)
  obtain ⟨ζ, hζ⟩ := kurRoots l (l ^ 2 - 1) hpos hnd
  have hζ' : IsPrimitiveRoot ((MaximalUnramifiedExtension l).subtype ζ) (l ^ 2 - 1) :=
    hζ.map_of_injective (MaximalUnramifiedExtension l).subtype.injective
  have hprod := Polynomial.X_pow_sub_one_eq_prod hpos hζ'
  have hev := congrArg (Polynomial.eval r) hprod
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at hev
  by_contra hcon
  have hcon : ∀ η : ℂ_[l], η ^ (l ^ 2 - 1) = 1 → 1 ≤ ‖r - η‖ := by
    intro η h1
    by_contra h2
    exact hcon ⟨η, h1, not_le.1 h2⟩
  have h1 : (1 : ℝ) ≤ ‖∏ η ∈ Polynomial.nthRootsFinset (l ^ 2 - 1) (1 : ℂ_[l]), (r - η)‖ := by
    rw [norm_prod]
    calc (1 : ℝ) = ∏ _η ∈ Polynomial.nthRootsFinset (l ^ 2 - 1) (1 : ℂ_[l]), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun η hη =>
          hcon η ((Polynomial.mem_nthRootsFinset hpos 1).1 hη))
  rw [← hev] at h1
  exact absurd h (not_lt.2 h1)
end Formalism.L2.Th1.D.GaussNormEstimates
