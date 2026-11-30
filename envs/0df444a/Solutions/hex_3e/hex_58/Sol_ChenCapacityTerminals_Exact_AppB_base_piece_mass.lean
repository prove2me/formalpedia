-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.base_piece_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:06:50.335684+00:00
-- url     : https://prove2.me/submissions/818af7b5-b3e1-46a1-980a-790bbd306c4a

import Mathlib.Tactic

set_option autoImplicit false

theorem solution (h : ℕ) :
    let d : ℕ := 2 ^ (h + 2)
    let k : ℕ := 2 * d
    -- indegrees in the base piece of one copy (x, p, q and the d - 3 leaves of x):
    --   x: the arc q → x, the d - 3 leaf returns, the h unit arcs a_i → x, and one unit from each
    --      of the three donors of every other copy;
    --   p: x → p, r → p, and the h unit arcs o_i → p;   q: p → q, r → q, o_1 → q;
    --   each leaf: its heavy arc from x
    let degx : ℕ := 1 + (d - 3) + h + 3 * (k - 1)
    let degp : ℕ := 2 + h
    let degq : ℕ := 3
    let degleaves : ℕ := (d - 3) * 1
    -- indegree-plus-one mass of the base piece (d vertices)
    d + (degx + degp + degq + degleaves) = 3 * d + 2 * h + 3 * (k - 1) ∧
    3 * d + 2 * h + 3 * (k - 1) < 10 * d := by
  intro d k degx degp degq degleaves
  have hd : 4 ≤ d := by
    show 4 ≤ 2 ^ (h + 2)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (h + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hh : 2 * h < d := by
    show 2 * h < 2 ^ (h + 2)
    have : h < 2 ^ h := Nat.lt_two_pow_self
    calc 2 * h < 2 * 2 ^ h := by omega
      _ ≤ 2 ^ (h + 2) := by rw [pow_add]; omega
  refine ⟨?_, ?_⟩
  · simp only [degx, degp, degq, degleaves, k]
    omega
  · simp only [k]
    omega
