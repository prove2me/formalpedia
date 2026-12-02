-- Prove2me | solution 1 for P2M_Formalism_CohomologicalDescent_LC_exchange__4c6f8901b21e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T08:47:17.464617+00:00
-- url     : https://prove2.me/submissions/a153eb28-e8c9-469c-b9d6-de8e1c5900ba

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
import Theorems.hex_5b.hex_0b.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_mul_jucysMurphy_eq_sub_one
import Theorems.hex_5a.hex_07.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_adjacent_commute_jucysMurphy_far
import Theorems.hex_14.hex_c3.Thm_Formalism_CohomologicalDescent_LC_commute_casimir_zero
import Theorems.hex_9e.hex_2e.Thm_Formalism_CohomologicalDescent_LC_lc_c_ss
import Theorems.hex_c2.hex_ed.Thm_Formalism_CohomologicalDescent_LC_permutation_weight_invariant
import Theorems.hex_bd.hex_5b.Thm_Formalism_CohomologicalDescent_LC_to_symmetric_y_x
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem exchange_aux {K P M : Type} {q : ℕ} [Field K] [AddCommGroup M] [Module K M] [DecidableEq P]
    (EM : Fin q → Fin q → Module.End K M) (n : ℕ) (lam2 : Fin q → ℕ) (c : Fin n → ℤ)
    (z : Tens (Fin q) P M n) (j : Fin n) (hj : j.val + 1 < n) (hz : IsWt K EM lam2 c z)
    (hd : ((c j - c ⟨j.val + 1, hj⟩ : ℤ) : K) ≠ 0) :
    IsWt K EM lam2 (c ∘ Equiv.swap j ⟨j.val + 1, hj⟩)
      (permY K (Equiv.swap j ⟨j.val + 1, hj⟩) z + (((c j - c ⟨j.val + 1, hj⟩ : ℤ) : K))⁻¹ • z) := by
  set j1 : Fin n := ⟨j.val + 1, hj⟩ with hj1
  set s : Module.End K (Tens (Fin q) P M n) := permY K (Equiv.swap j j1) with hs
  have hss : ∀ x, s (s x) = x := fun x => by
    have := lc_c_ss (k := K) (R := Fin q) (P := P) (M := M) j j1
    rw [← Module.End.mul_apply, this]; rfl
  have hR := swap_mul_jucysMurphy_eq_sub_one K (P := P) EM j hj
  have hRw : ∀ w, s (xJM K EM j w) = xJM K EM j1 (s w) - w := fun w => by
    have := congrArg (fun T : Module.End K (Tens (Fin q) P M n) => T w) hR
    simpa [Module.End.mul_apply, LinearMap.sub_apply] using this
  have hA : ∀ x, xJM K EM j (s x) = s (xJM K EM j1 x) - x := by
    intro x
    have h := hRw (s x)
    rw [hss] at h
    have := congrArg s h
    rw [hss, map_sub, hss] at this
    exact this
  have hB : ∀ w, xJM K EM j1 (s w) = s (xJM K EM j w) + w := by
    intro w; rw [hRw]; abel
  have hjj1 : j ≠ j1 := by intro h; have := congrArg Fin.val h; simp [hj1] at this
  refine ⟨?_, fun l => ?_⟩
  · have hcom := commute_casimir_zero (k := K) (R := Fin q) (P := P) (M := M) (n := n) EM s
      (fun a b => LinearMap.ext fun x => funext fun g => rfl)
    have hC : Cas K EM 0 (s z) = s (Cas K EM 0 z) := by
      rw [← Module.End.mul_apply, ← hcom.eq, Module.End.mul_apply]
    rw [map_add, hC, hz.1, map_smul, map_smul, hz.1, smul_add, smul_comm]
  · by_cases hl : l = j
    · subst hl
      simp only [Function.comp_apply, Equiv.swap_apply_left]
      rw [map_add, hA, hz.2, map_smul, map_smul, hz.2]
      push_cast at hd ⊢
      match_scalars <;> field_simp <;> ring
    · by_cases hl1 : l = j1
      · subst hl1
        simp only [Function.comp_apply, Equiv.swap_apply_right]
        rw [map_add, hB, hz.2, map_smul, map_smul, hz.2]
        push_cast at hd ⊢
        match_scalars <;> field_simp <;> ring
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hl hl1]
        have hcm := swap_adjacent_commute_jucysMurphy_far K (P := P) EM j hj l hl hl1
        have : xJM K EM l (s z) = s (xJM K EM l z) := by
          rw [← Module.End.mul_apply, ← hcm.eq, Module.End.mul_apply]
        rw [map_add, this, hz.2, map_smul, map_smul, hz.2, smul_add, smul_comm]
theorem solution : Exchange := by
  intro K P M q _ _ _ _ _ EM n lam2 c z j hj hz hne
  exact exchange_aux EM n lam2 c z j hj hz (by exact_mod_cast sub_ne_zero.mpr hne)

