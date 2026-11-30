-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.weight_content_update
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:45:34.626918+00:00
-- url     : https://prove2.me/submissions/73868375-084f-4481-bec9-1620ae0ae4f5

import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {R P : Type*} [DecidableEq R] [DecidableEq P]
theorem _root_.solution {n : ℕ} (g : Fin n → R × P) (j : Fin n) (b' : R) :
    beta (cont (Function.update g j (b', (g j).2))) + Pi.single (Sum.inr b') 1 - Pi.single (Sum.inr (g j).1) 1 =
      beta (cont g)  := by
  funext x
  unfold Formalism.CohomologicalDescent.Symmetrization.beta Formalism.CohomologicalDescent.Symmetrization.cont
  have cnt : ∀ (p : R × P → Prop) [DecidablePred p] (f : Fin n → R × P),
      Multiset.countP p (Finset.univ.val.map f) = ∑ s, if p (f s) then 1 else 0 := by
    intro p _ f
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter]
  have split : ∀ (q : R × P → ℕ) , (∑ s, q (Function.update g j (b', (g j).2) s)) + q (g j)
      = (∑ s, q (g s)) + q (b', (g j).2) := by
    intro q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ (fun s => q (g s)) (Finset.mem_univ j),
      Function.update_self]
    rw [Finset.sum_congr rfl (fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)])]
    ring
  rcases x with α | b
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply, reduceCtorEq, if_false, add_zero, sub_zero,
      Sum.elim_inl, Subtype.coe_mk, cnt]
    have h := split (fun v => if v.2 = α then 1 else 0)
    have e : (if (b', (g j).2).2 = α then 1 else 0 : ℕ) = (if (g j).2 = α then 1 else 0) := rfl
    rw [e] at h
    exact_mod_cast Nat.add_right_cancel h
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply, Sum.inr.injEq, Sum.elim_inr, Subtype.coe_mk, cnt]
    have h := split (fun v => if v.1 = b then 1 else 0)
    have e1 : (if b = b' then 1 else 0 : ℤ) = ((if (b', (g j).2).1 = b then 1 else 0 : ℕ) : ℤ) := by
      simp only [eq_comm]; split_ifs <;> simp
    have e2 : (if b = (g j).1 then 1 else 0 : ℤ) = ((if (g j).1 = b then 1 else 0 : ℕ) : ℤ) := by
      simp only [eq_comm]; split_ifs <;> simp
    rw [e1, e2]
    have h' := congrArg (fun n : ℕ => (n : ℤ)) h
    simp only [Nat.cast_add] at h'
    linarith only [h']

