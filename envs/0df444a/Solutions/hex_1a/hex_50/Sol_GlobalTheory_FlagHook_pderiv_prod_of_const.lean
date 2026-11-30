-- Prove2me | solution 1 for GlobalTheory.FlagHook.pderiv_prod_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:50.408841+00:00
-- url     : https://prove2.me/submissions/b2a110f5-c802-4598-a592-78f0497b7905

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution {σ κ : Type} [DecidableEq κ] (i : σ) (S : Finset κ)
    (f : κ → MvPolynomial σ ℝ) (e : κ → ℝ) (he : ∀ k, pderiv i (f k) = C (e k)) :
    pderiv i (∏ k ∈ S, f k) = ∑ k ∈ S, C (e k) * ∏ l ∈ S.erase k, f l := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, erase_insert ha, pderiv_mul, he, ih, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hak : a ≠ k := fun h => ha (h ▸ hk)
    rw [erase_insert_of_ne hak, prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring
end GlobalTheory.FlagHook
