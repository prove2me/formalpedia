-- Prove2me | solution 1 for ProperEqExtensive.Sec2.profDist_triangle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:13:20.157017+00:00
-- url     : https://prove2.me/submissions/b8032e17-7efe-4d3b-b695-d93d850ff149

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

/-- flatten a profile into Euclidean space over the sigma type of all sequences -/
noncomputable def flat (Γ : EFG) (x : Γ.Profile) : EuclideanSpace ℝ (Σ i : Fin Γ.n, Fin (Γ.T i).m) :=
  (WithLp.equiv 2 _).symm fun p => x p.1 p.2

theorem profDist_eq_norm (Γ : EFG) (x y : Γ.Profile) :
    Γ.profDist x y = ‖flat Γ x - flat Γ y‖ := by
  rw [EuclideanSpace.norm_eq, EFG.profDist, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  simp [flat, Real.norm_eq_abs, sq_abs]

theorem profDist_triangle' (Γ : EFG) (x y z : Γ.Profile) :
    Γ.profDist x x = 0 ∧ Γ.profDist x y = Γ.profDist y x ∧
      Γ.profDist x z ≤ Γ.profDist x y + Γ.profDist y z := by
  simp only [profDist_eq_norm]
  refine ⟨by simp, norm_sub_rev _ _, norm_sub_le_norm_sub_add_norm_sub _ _ _⟩

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution (Γ : EFG) (x y z : Γ.Profile) :
    Γ.profDist x x = 0 ∧ Γ.profDist x y = Γ.profDist y x ∧
      Γ.profDist x z ≤ Γ.profDist x y + Γ.profDist y z :=
  ProperEqExtensive.Sec2.profDist_triangle' Γ x y z
