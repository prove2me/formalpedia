-- Prove2me | solution 1 for HKOT23.FiniteSampler.givens_sweep_in_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:56.848857+00:00
-- url     : https://prove2.me/submissions/a8b211ee-1b38-4c91-90ad-4c3abb84d990

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (H : Subgroup (Matrix.specialUnitaryGroup I ℂ)) (pivot : I)
    (rot : ∀ (j : I), j ≠ pivot → ∀ v : I → ℂ,
      ∃ U : Matrix.specialUnitaryGroup I ℂ, U ∈ H ∧
        (U.val *ᵥ v) j = 0 ∧
        (∃ r : ℝ, 0 ≤ r ∧ (U.val *ᵥ v) pivot = r) ∧
        ∀ k, k ≠ pivot → k ≠ j → (U.val *ᵥ v) k = v k)
    (v : I → ℂ) :
    ∃ U : Matrix.specialUnitaryGroup I ℂ, U ∈ H ∧
      (∀ j, j ≠ pivot → (U.val *ᵥ v) j = 0) ∧
      ((∃ j, j ≠ pivot) → ∃ r : ℝ, 0 ≤ r ∧ (U.val *ᵥ v) pivot = r) := by
  classical
  have Hs (s : Finset I) (hp : pivot ∉ s) :
      ∃ U : Matrix.specialUnitaryGroup I ℂ, U ∈ H ∧
      (∀ j ∈ s, (U.val *ᵥ v) j = 0) ∧
      (s.Nonempty → ∃ r : ℝ, 0 ≤ r ∧ (U.val *ᵥ v) pivot = r) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,H.one_mem,by simp,by simp⟩
    | insert j s hj ih =>
      have hne : j ≠ pivot := by intro e; subst j; exact hp (Finset.mem_insert_self _ _)
      obtain ⟨U,hU,hzero,_⟩ := ih (fun h => hp (Finset.mem_insert_of_mem h))
      obtain ⟨R,hR,hrz,hrp,hrkeep⟩ := rot j hne (U.val *ᵥ v)
      refine ⟨R*U,H.mul_mem hR hU,?_,?_⟩
      · intro k hk
        change ((R.val*U.val) *ᵥ v) k = 0
        rw [← Matrix.mulVec_mulVec]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hrz
        · rw [hrkeep k (fun h => by subst k; exact hp (Finset.mem_insert_of_mem hk))
            (fun h => by subst k; exact hj hk)]
          exact hzero k hk
      · intro _
        change ∃ r : ℝ, 0 ≤ r ∧ ((R.val*U.val) *ᵥ v) pivot = r
        rw [← Matrix.mulVec_mulVec]
        exact hrp
  obtain ⟨U,hU,hz,hp⟩ := Hs ((Finset.univ : Finset I).erase pivot) (by simp)
  exact ⟨U,hU,fun j hj => hz j (by simp [hj]),fun ⟨j,hj⟩ => hp ⟨j,by simp [hj]⟩⟩
