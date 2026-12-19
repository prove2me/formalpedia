-- Prove2me | solution 1 for ProperEqExtensive.Sec3.km_tiebreak
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:04:58.846356+00:00
-- url     : https://prove2.me/submissions/194e6c4b-36fd-46d7-afae-d548d2b4cb9f

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem km_tiebreak' :
    ∃ e e' : Fin (2 ^ 1) → (Fin 1 → Bool),
      IsKMOrder (fun _ => (0 : ℝ)) e ∧ IsKMOrder (fun _ => (0 : ℝ)) e' ∧
      kmPoly e 0 = 1 ∧ kmPoly e' 0 = Polynomial.X ∧
      kmLeadExp e 0 = 0 ∧ kmLeadExp e' 0 = 1 := by
  let e : Fin (2 ^ 1) → (Fin 1 → Bool) := fun i _ => decide ((i : ℕ) = 0)
  let e' : Fin (2 ^ 1) → (Fin 1 → Bool) := fun i _ => decide ((i : ℕ) = 1)
  have hbij : ∀ f : Fin (2 ^ 1) → (Fin 1 → Bool), f 0 ≠ f 1 → Function.Bijective f := by
    intro f hf
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by simp⟩
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hf | exact absurd h.symm hf
  have hord : ∀ f : Fin (2 ^ 1) → (Fin 1 → Bool), ∀ i j : Fin (2 ^ 1), i ≤ j →
      ip (fun _ => (0 : ℝ)) (hcVec (f j)) ≤ ip (fun _ => (0 : ℝ)) (hcVec (f i)) := by
    intro f i j _; simp [ip]
  have hp : kmPoly e 0 = 1 := by
    simp [kmPoly, e, Fin.sum_univ_two]
  have hp' : kmPoly e' 0 = Polynomial.X := by
    simp [kmPoly, e', Fin.sum_univ_two]
  refine ⟨e, e', ⟨hbij e ?_, hord e⟩, ⟨hbij e' ?_, hord e'⟩, hp, hp', ?_, ?_⟩
  · intro h; have := congrFun h 0; simp [e] at this
  · intro h; have := congrFun h 0; simp [e'] at this
  · simp [kmLeadExp, hp]
  · simp [kmLeadExp, hp']

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution :
    ∃ e e' : Fin (2 ^ 1) → (Fin 1 → Bool),
      IsKMOrder (fun _ => (0 : ℝ)) e ∧ IsKMOrder (fun _ => (0 : ℝ)) e' ∧
      kmPoly e 0 = 1 ∧ kmPoly e' 0 = Polynomial.X ∧
      kmLeadExp e 0 = 0 ∧ kmLeadExp e' 0 = 1 :=
  ProperEqExtensive.Sec3.km_tiebreak'
