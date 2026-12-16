-- Prove2me | solution 1 for OpenProblems.QEDM045.claim
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T06:05:12.372403+00:00
-- url     : https://prove2.me/submissions/b2c37aa0-57d4-4ece-aaf8-e6a81d11d61c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bb.hex_97.Def_QED_M045
import Theorems.hex_f0.hex_6c.Thm_OpenProblems_QEDM045Aux_symbolic_dynamics

set_option autoImplicit false
open OpenProblems.QEDM045

/-- The horseshoe/symbolic-dynamics child implies positive topological entropy
of the symmetric ABC flow: `2^n` coding points yield an `(n, ε)`-separated set
of the same cardinality, so `exp((log 2) n) = 2^n` points. -/
theorem solution : Claim := by
  intro Φ hΦ
  rcases OpenProblems.QEDM045Aux.symbolic_dynamics Φ hΦ with ⟨ε, hε, hx⟩
  refine ⟨ε, hε, Real.log 2, Real.log_pos (by norm_num), ?_⟩
  intro N
  rcases hx N with ⟨x, hinbox, hsep⟩
  refine ⟨N, le_rfl, ?_⟩
  let S : Finset R3 := Finset.univ.image x
  have hdist_self : ∀ z : R3, torusDist z z = 0 := by
    intro z
    simp [torusDist, circDist]
  have hinj : Function.Injective x := by
    intro w w' hxx
    by_contra hne
    rcases hsep w w' hne with ⟨k, hk, hgt⟩
    rw [hxx] at hgt
    have hz : torusDist (Φ (k : ℝ) (x w')) (Φ (k : ℝ) (x w')) = 0 := hdist_self _
    rw [hz] at hgt
    linarith
  have hS : S.card = 2 ^ N := by
    dsimp [S]
    rw [Finset.card_image_of_injective Finset.univ hinj]
    simp
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
    exact hinbox w
  · intro y hy z hz hne
    rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨w', _, rfl⟩
    have hne' : w ≠ w' := by
      intro h
      apply hne
      rw [h]
    exact hsep w w' hne'
  · rw [hS]
    have h2 : Real.exp (Real.log 2 * (N : ℝ)) = (2 : ℝ) ^ N := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2]
    norm_num [Nat.cast_pow]
