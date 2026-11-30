-- Prove2me | solution 1 for GlobalTheory.Harm.HighestUnique.exists_eq_mul_prod_minors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:36:00.666809+00:00
-- url     : https://prove2.me/submissions/4bb01084-f642-4ba8-928e-71b93f5df387

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Theorems.hex_c4.hex_ae.Thm_GlobalTheory_Capelli_colOp_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_4c.hex_3a.Thm_GlobalTheory_eq_mul_prod_minors
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_rowAdd_invariant_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]
variable [CharZero K] {p q n : ℕ}
namespace GlobalTheory.Harm.HighestUnique
theorem _root_.solution [DecidableEq σ] (z : Fin p × Fin n → σ)
    (hz : Function.Injective z) (e : Fin p → Fin n) (he : Function.Injective e)
    {P : MvPolynomial σ K} (c : Fin p → ℕ)
    (hrow : ∀ i, ∀ m ∈ P.support, ∑ k, m (z (i, k)) = partOf c i)
    (hinv : ∀ i j : Fin p, i < j → ∀ t : K,
      bind₁ (fun s => X s + ∑ k, if s = z (j, k) then C t * X (z (i, k)) else 0) P = P)
    (hv : ∀ i k, k ∉ Set.range e → z (i, k) ∉ P.vars)
    (hcol : ∀ k l, k < l → colOp K z (e k) (e l) P = 0) :
    ∃ Q : MvPolynomial σ K, (∀ w : Fin p × Fin p, z (w.1, e w.2) ∉ Q.vars) ∧
      P = Q * ∏ i : Fin p, (Matrix.of fun a b : Fin (i.val + 1) =>
        (X (z (lead i a, e (lead i b))) : MvPolynomial σ K)).det ^ c i := by
  refine eq_mul_prod_minors (fun w => z (w.1, e w.2))
    (hz.comp (Function.injective_id.prodMap he)) P c (fun i m hm => ?_) (fun i j hij => ?_)
    fun k l hkl => ?_
  · rw [← partOf, ← hrow i m hm]
    refine Fintype.sum_of_injective e he _ _ (fun k hk => ?_) fun _ => rfl
    by_contra h0
    exact hv i k hk ((mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 h0⟩)
  · have h₁ := ((rowAdd_invariant_iff (fun k => z (i, k)) (fun k => z (j, k))
      (fun k l e => by simpa using hz e)
      (fun k l e => hij.ne (congrArg Prod.fst (hz e))) P).out 1 2).1 (hinv i j hij)
    refine ((rowAdd_invariant_iff (fun k => z (i, e k)) (fun k => z (j, e k))
      (fun k l e => he (by simpa using hz e))
      (fun k l e => hij.ne (congrArg Prod.fst (hz e))) P).out 2 1).1 (Eq.trans ?_ h₁)
    refine Fintype.sum_of_injective e he _ _ (fun k hk => ?_) fun _ => rfl
    rw [pderiv_eq_zero_of_notMem_vars (hv j k hk), mul_zero]
  · exact ((rowAdd_invariant_iff (fun i => z (i, e k)) (fun i => z (i, e l))
      (fun k l e => by simpa using hz e)
      (fun i j e => hkl.ne (he (congrArg Prod.snd (hz e)))) P).out 2 1).1
      ((colOp_apply _ _ _ _).symm.trans (hcol k l hkl))
end GlobalTheory.Harm.HighestUnique
