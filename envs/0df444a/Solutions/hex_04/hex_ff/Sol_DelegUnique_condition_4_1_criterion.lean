-- Prove2me | solution 1 for DelegUnique.condition_4_1_criterion
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:09:47.091685+00:00
-- url     : https://prove2.me/submissions/28e3588e-1dc0-49e5-90b0-145250b6eaa9

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
namespace DelegUnique

/-- **Condition (4.1) criterion** (arXiv:2602.21470v1, Section 4, p. 17, (4.1)). For every profile
`a*`, `G` is strategically equivalent to an enforcement game with self-enforcing profile `a*` if
and only if there are weights `γ_i > 0` with
`Φ(a) = ∑_i γ_i (u_i(a_i, a_{-i}) − u_i(a*_i, a_{-i})) < 0` for every `a ≠ a*`. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (aStar : ∀ i, A i) :
    (∃ v : ι → (∀ i, A i) → ℝ, IsEnforcementGame v aStar ∧ StratEquiv u v) ↔
      ∃ γ : ι → ℝ, (∀ i, 0 < γ i) ∧ ∀ a, a ≠ aStar → localPotential u γ aStar a < 0 := by
  constructor
  · rintro ⟨v, ⟨_, hge, hlt⟩, ⟨γ, β, hγ, hv⟩⟩
    refine ⟨γ, hγ, fun a ha => ?_⟩
    have hle : localPotential u γ aStar a ≤ ∑ i, v i a := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hupd : (fun j : {j : ι // j ≠ i} => Function.update a i (aStar i) j.1) = (fun j : {j : ι // j ≠ i} => a j.1) := by
        ext j; exact Function.update_of_ne j.2 (aStar i) a
      have h1 := hv i a
      have h2 := hv i (Function.update a i (aStar i))
      rw [hupd] at h2
      have h3 := hge i a
      linarith
    linarith [hlt a ha]
  · rintro ⟨γ, hγ, hΦ⟩
    refine ⟨fun i a => γ i * (u i a - u i (Function.update a i (aStar i))), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i; simp [Function.update_eq_self]
    · intro i a; simp [Function.update_idem]
    · intro a ha; exact hΦ a ha
    · refine ⟨γ, fun i a_ => - u i (fun j => if h : j = i then h ▸ aStar i else a_ ⟨j, h⟩), hγ, ?_⟩
      intro i a
      dsimp only
      have hfun : (fun j => if h : j = i then h ▸ aStar i else a j) = Function.update a i (aStar i) := by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      rw [hfun]
      ring

end DelegUnique

