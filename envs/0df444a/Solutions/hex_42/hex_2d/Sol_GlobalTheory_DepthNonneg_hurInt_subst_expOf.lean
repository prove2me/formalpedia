-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.hurInt_subst_expOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:44.693414+00:00
-- url     : https://prove2.me/submissions/d7487903-437a-434c-9b77-13b129a34dbc

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_44.hex_19.Thm_GlobalTheory_DepthNonneg_mfact_fintype
import Theorems.hex_df.hex_8f.Thm_GlobalTheory_DepthNonneg_mvIsInt_mul
import Theorems.hex_3c.hex_56.Thm_GlobalTheory_DepthNonneg_mvIsInt_sum
import Theorems.hex_f0.hex_a4.Thm_GlobalTheory_DepthNonneg_constantCoeff_subst_mem
import Theorems.hex_ae.hex_01.Thm_GlobalTheory_FGDepth_isExp_expOf
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_4e.hex_a4.Thm_GlobalTheory_T_exists_integral_invariant_derivation_log
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
variable [CharZero C]
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {d : ℕ} (G : LogFGL v d) {f : MvPowerSeries (Fin d) C}
    (hf : MvIsInt v f) : HurInt v (subst (expOf G) f) := by
  classical
  obtain ⟨D, hD, hJ⟩ := GlobalTheory.T.exists_integral_invariant_derivation_log C v d G
  have hS : HasSubst (expOf G) := hasSubst_of_constantCoeff_zero (isExp_expOf G).1
  suffices h : ∀ n, ∀ α : Fin d →₀ ℕ, ∑ i, α i = n → ∀ f : MvPowerSeries (Fin d) C,
      MvIsInt v f → (mfact α : C) * coeff α (subst (expOf G) f) ∈ intSub v from
    fun α => h _ α rfl f hf
  intro n
  induction n with
  | zero =>
    intro α hα f hf
    have : α = 0 := by
      ext i; exact (Finset.sum_eq_zero_iff.mp hα) i (Finset.mem_univ i)
    subst this
    rw [coeff_zero_eq_constantCoeff]
    simp only [mfact, Finsupp.prod_zero_index, one_mul]
    exact constantCoeff_subst_mem hS
      (fun s => by rw [(isExp_expOf G).1 s]; exact Subring.zero_mem _) hf
  | succ n ih =>
    intro α hα f hf
    obtain ⟨k, hk⟩ : ∃ k, α k ≠ 0 := by
      by_contra h; push Not at h; simp [h] at hα
    obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single k 1 := ⟨α - Finsupp.single k 1, by
      ext i
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega⟩
    have hsum : ∑ i, β i = n := by
      have : ∑ i, (β + Finsupp.single k 1 : Fin d →₀ ℕ) i = ∑ i, β i + 1 := by
        simp [Finset.sum_add_distrib, Finsupp.single_apply]
      omega
    have hm : (mfact (β + Finsupp.single k 1) : C) = mfact β * ((β k : C) + 1) := by
      rw [mfact_fintype, mfact_fintype]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      have : ∀ i ∈ Finset.univ.erase k,
          (((β + Finsupp.single k 1 : Fin d →₀ ℕ) i).factorial : C) = ((β i).factorial : C) := by
        intro i hi
        simp [Finsupp.single_apply, Ne.symm (Finset.ne_of_mem_erase hi)]
      rw [Finset.prod_congr rfl this]
      simp [Nat.factorial_succ]
      ring
    rw [hm, mul_assoc, hJ f k β]
    refine ih β hsum _ ?_
    refine mvIsInt_sum _ fun l => mvIsInt_mul (hD k l) fun γ => ?_
    show ((γ l : C) + 1) * coeff (γ + Finsupp.single l 1) f ∈ intSub v
    exact Subring.mul_mem _ (Subring.add_mem _ (natCast_mem _ _) (Subring.one_mem _)) (hf _)
end GlobalTheory.DepthNonneg
