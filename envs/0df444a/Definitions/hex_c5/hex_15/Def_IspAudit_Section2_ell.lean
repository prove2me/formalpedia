-- Prove2me | Definitions.hex_c5.hex_15.Def_IspAudit_Section2_ell
-- name    : IspAudit_Section2_ell
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-14T08:56:08.514352+00:00
-- url     : https://prove2.me/theorems/c515749f-6460-567c-a290-b0c025f16584
-- title:
--   The degree-weighted coefficient sum of a polynomial
-- statement:
--   For $p \in \mathbb{C}[X]$ this definition introduces the degree-weighted coefficient sum
--
--   $$
--   \ell(p) \;=\; \sum_{j \in \operatorname{supp}(p)} j \, \bigl\lvert p_j \bigr\rvert ,
--   $$
--
--   where $p_j$ is the coefficient of $X^{j}$ and $\operatorname{supp}(p)$ is the set of exponents with nonzero coefficient.
--
--   The weight $j$ is what distinguishes this quantity from the plain coefficient sum $\ell_1(p)$: it charges each monomial for its degree. It is the constant that controls the Lipschitz constant of the evaluation of a polynomial at a contraction, and it is the quantity whose growth under the shift $p \mapsto X^2 p$ the accompanying propositions record.
--
--   **Formalization Note** The degree $j$ is a natural number read as a real number, so every summand is a product of nonnegative reals.
-- source:
--   anthropics/formal-math, Minimal/Blocks.lean, commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0), transcribed verbatim; audit bundle: https://doi.org/10.5281/zenodo.25176953

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial Module
open scoped InnerProductSpace

namespace IspAudit.Section2

noncomputable def ell (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, (j : ℝ) * ‖p.coeff j‖

end IspAudit.Section2


