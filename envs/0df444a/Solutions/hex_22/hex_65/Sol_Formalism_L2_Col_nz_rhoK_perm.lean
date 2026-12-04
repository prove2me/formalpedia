-- Prove2me | solution 1 for Formalism.L2.Col.nz_rhoK_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:03.571142+00:00
-- url     : https://prove2.me/submissions/f148cbf1-9cd6-43f1-9197-01a053403ab9

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_64.hex_f6.Thm_Formalism_L2_Col_nz_rhoK_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (s : Equiv.Perm (Fin n)) (h1 : ∀ τ x, (lam τ).w (s x) = (lam τ).w x)
    (h2 : ∀ x, s x ≠ x → Even (∑ τ, (lam τ).w x)) :
    rhoK lam (fun _ => permGL K s) (nzExt K lam) = nzExt K lam := by
  obtain ⟨k, hk⟩ : ∃ k, s.support.card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    by_cases hs : s = 1
    · subst hs
      have : (fun _ : ι => permGL K (1 : Equiv.Perm (Fin n))) = 1 := by
        funext τ
        rw [map_one]
        rfl
      rw [this, map_one]
      rfl
    · obtain ⟨x, hx⟩ : ∃ x, s x ≠ x := by
        by_contra hc
        push Not at hc
        exact hs (Equiv.ext hc)
      set s' : Equiv.Perm (Fin n) := Equiv.swap x (s x) * s with hs'
      have hcard : s'.support.card < k := by
        rw [← hk]
        exact Equiv.Perm.card_support_swap_mul hx
      have hsw : ∀ τ y, (lam τ).w (Equiv.swap x (s x) y) = (lam τ).w y := by
        intro τ y
        by_cases hy1 : y = x
        · rw [hy1, Equiv.swap_apply_left, h1]
        · by_cases hy2 : y = s x
          · rw [hy2, Equiv.swap_apply_right, h1]
          · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
      have h1' : ∀ τ y, (lam τ).w (s' y) = (lam τ).w y := by
        intro τ y
        rw [hs', Equiv.Perm.mul_apply, hsw, h1]
      have h2' : ∀ y, s' y ≠ y → Even (∑ τ, (lam τ).w y) := by
        intro y hy
        apply h2
        intro hsy
        apply hy
        rw [hs', Equiv.Perm.mul_apply, hsy]
        apply Equiv.swap_apply_of_ne_of_ne
        · intro hyx
          exact hx (by rw [← hyx]; exact hsy)
        · intro hyx
          have : s y = s x := by rw [hsy]; exact hyx
          exact hx (by rw [← s.injective this]; exact hsy)
      have hdec : s = Equiv.swap x (s x) * s' := by
        rw [hs', ← mul_assoc, Equiv.swap_mul_self, one_mul]
      have hfun : (fun _ : ι => permGL K s) =
          (fun _ : ι => permGL K (Equiv.swap x (s x))) * fun _ : ι => permGL K s' := by
        funext τ
        rw [Pi.mul_apply, ← map_mul, ← hdec]
      rw [hfun, map_mul, Module.End.mul_apply, ih _ hcard s' h1' h2' rfl]
      exact nz_rhoK_swap K lam (Ne.symm hx) (fun τ => (h1 τ x).symm) (h2 x hx)
end Formalism.L2.Col
