-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.depth_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:43:00.61647+00:00
-- url     : https://prove2.me/submissions/7695780c-1221-4bed-943b-329f79be8baa

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_0e.hex_4a.Thm_GlobalTheory_DepthNonneg_hurInt_subst
import Theorems.hex_32.hex_39.Thm_GlobalTheory_DepthNonneg_mvIsInt_X
import Theorems.hex_42.hex_2d.Thm_GlobalTheory_DepthNonneg_hurInt_subst_expOf
import Theorems.hex_c2.hex_a8.Thm_GlobalTheory_DepthNonneg_hurInt_dpow_linear
import Theorems.hex_35.hex_05.Thm_GlobalTheory_DepthNonneg_hurInt_subst_dpow
import Theorems.hex_ae.hex_01.Thm_GlobalTheory_FGDepth_isExp_expOf
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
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
namespace GlobalTheory.DepthNonneg
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (κ : Type) [Fintype κ] [DecidableEq κ] (d : κ → ℕ) (G : ∀ b, LogFGL v (d b)) (ι : κ → Type) [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)] (u : ∀ b, ι b → Fin (d b) → C) (P : MvPolynomial (Σ b, ι b) C), (∀ b a e, IsIntV v (u b a e)) → (∀ α, IsIntV v (P.coeff α)) → 0 ≤ depth G u P := by
  intro C _ _ v κ _ _ d G ι _ _ u P hu hP
  classical
  have hℓS : ∀ b, HasSubst (fun e : Fin (d b) =>
      ∑ a, u b a e • (X ⟨b, a⟩ : MvPowerSeries (Σ b, ι b) C)) :=
    fun b => hasSubst_of_constantCoeff_zero (fun e => by simp)
  have hexp : ∀ b (e : Fin (d b)), HurInt v (expOf (G b) e) := fun b e => by
    have := hurInt_subst_expOf (G b) (mvIsInt_X (v := v) e)
    rwa [subst_X (hasSubst_of_constantCoeff_zero (isExp_expOf (G b)).1)] at this
  have hE : ∀ x, HurInt v (expAlong G u x) := fun x =>
    hurInt_subst_dpow (hℓS x.1)
      (fun e n => hurInt_dpow_linear Finset.univ _ (fun a => hu x.1 a e) _ n) (hexp x.1 x.2)
  have hE0 : ∀ x, constantCoeff (expAlong G u x) = 0 := fun x =>
    constantCoeff_subst_eq_zero (hℓS x.1) (fun e => by simp) ((isExp_expOf (G x.1)).1 x.2)
  have hES : HasSubst (expAlong G u) := hasSubst_of_constantCoeff_zero hE0
  unfold depth
  refine le_iInf fun f => ?_
  have hg := hurInt_subst hES hE f.2
  have hmem : derivAt0 P (subst (expAlong G u) f.1) ∈ intSub v :=
    Subring.sum_mem _ fun α _ => by
      rw [mul_assoc]; exact Subring.mul_mem _ (hP α) (hg α)
  exact WithBot.coe_le_coe.mpr hmem
end GlobalTheory.DepthNonneg
