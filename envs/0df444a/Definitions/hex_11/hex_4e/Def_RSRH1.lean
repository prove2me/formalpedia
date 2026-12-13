-- Prove2me | Definitions.hex_11.hex_4e.Def_RSRH1
-- name    : RSRH1
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:57:57.543502+00:00
-- url     : https://prove2.me/theorems/114e77ff-751d-5354-8969-ec1043b855ed
-- title:
--   RSBounds mobius003 port RSRH1
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. FiniteRH 1894438.5122 via platform platt_grh_verification (q=1)
-- source:
--   Garald1/RSBounds @ 82d7a55f ::

import Mathlib
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Definitions.hex_7f.hex_e2.Def_PROBEFE6

/-!
`FiniteRH 1894438.5122` discharged from the platform's verified Platt GRH computation:
at modulus `q = 1` the unique Dirichlet character has `LFunction = riemannZeta`
(`DirichletCharacter.LFunction_modOne_eq`) and is primitive
(`DirichletCharacter.conductor_one`), and `platt_grh_verification` covers
`|ρ.im| ≤ 1e8 / q = 1e8`, which bounds `1894438.5122`.
-/

/-- Every zero of `riemannZeta` in the critical strip with imaginary part at most
`1894438.5122` lies on the line `re = 1/2`. -/
theorem rsFiniteRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
    |ρ.im| ≤ 1894438.5122 → ρ.re = 1 / 2 := by
  intro ρ hz h0 h1 him
  obtain ⟨ho, _⟩ := WeakGoldbach.platt_grh_verification (q := 1) 1 ProbeFE6.prim_one
  refine ho (by decide) (by norm_num) ρ ?_ h0 h1 (him.trans (by norm_num))
  have h2 : ((1 : DirichletCharacter ℂ 1).LFunction) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  rw [h2]
  exact hz


