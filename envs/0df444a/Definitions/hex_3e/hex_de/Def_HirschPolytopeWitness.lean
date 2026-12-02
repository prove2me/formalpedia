-- Prove2me | Definitions.hex_3e.hex_de.Def_HirschPolytopeWitness
-- name    : HirschPolytopeWitness
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T21:16:50.653478+00:00
-- url     : https://prove2.me/theorems/3edeb2f2-4945-5ca9-b52f-2cbb3de75b45
-- title:
--   Polytopes violating every polynomial diameter bound (witnesses of OAIHirsch.exists_hpoly_diameter_exceeds_polynomial_bound)
-- statement:
--   Names for the objects whose existence the Proved statement `OAIHirsch.exists_hpoly_diameter_exceeds_polynomial_bound` asserts. For natural numbers $c$ and $k$ there is an H-polytope $P = \{x \in \mathbb{R}^d \mid \langle a_i, x\rangle \le b_i,\ i < n\}$ (in the encoding `Hirsch.Hpoly` of the mission *The Polynomial Hirsch Conjecture*) that is nonempty and bounded and whose combinatorial diameter exceeds $c\,(n+d)^k$.
--
--   - `OAIHirsch.Witness.dim c k` is the dimension $d$;
--   - `OAIHirsch.Witness.rows c k` is the number $n$ of inequalities;
--   - `OAIHirsch.Witness.normal c k` is the family of normals $a_i \in \mathbb{R}^d$, and `OAIHirsch.Witness.bound c k` the family of right-hand sides $b_i$.
--
--   Each is chosen with `Classical.choose` from that statement, so the bundle imports it, and the properties above hold for these objects by `Classical.choose_spec`. The polytopes are OpenAI's counterexamples to the polynomial Hirsch conjecture ("Superpolynomial graph diameter of simple polytopes", November 24, 2026, openai/math result family 380); the statement only asserts that suitable ones exist, so they are not described explicitly here.
-- source:
--   Witnesses of the prove2.me statement OAIHirsch.exists_hpoly_diameter_exceeds_polynomial_bound (0cd4e448), proved from OpenAI, "Superpolynomial graph diameter of simple polytopes" (2026-11-24), OpenAI Math Release, https://github.com/openai/math (result family 380)

import Theorems.hex_0c.hex_d4.Thm_OAIHirsch_exists_hpoly_diameter_exceeds_polynomial_bound

/-! For each `c k : ℕ`, an H-polytope `{x ∈ ℝ^d | ⟪a i, x⟫ ≤ b i}` with `n` inequalities, nonempty and
bounded, whose combinatorial diameter exceeds `c * (n + d) ^ k`: the witnesses of the proved statement
`OAIHirsch.exists_hpoly_diameter_exceeds_polynomial_bound`, named by `Classical.choose`. -/

namespace OAIHirsch.Witness

open OAIHirsch

/-- The dimension of the witness polytope for `c` and `k`. -/
noncomputable def dim (c k : ℕ) : ℕ :=
  Classical.choose (exists_hpoly_diameter_exceeds_polynomial_bound c k)

/-- The number of inequalities of the witness polytope for `c` and `k`. -/
noncomputable def rows (c k : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (exists_hpoly_diameter_exceeds_polynomial_bound c k))

/-- The normals of the witness polytope for `c` and `k`. -/
noncomputable def normal (c k : ℕ) : Fin (rows c k) → EuclideanSpace ℝ (Fin (dim c k)) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_hpoly_diameter_exceeds_polynomial_bound c k)))

/-- The right-hand sides of the witness polytope for `c` and `k`. -/
noncomputable def bound (c k : ℕ) : Fin (rows c k) → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_hpoly_diameter_exceeds_polynomial_bound c k))))

end OAIHirsch.Witness


