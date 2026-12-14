-- Prove2me | Definitions.hex_0e.hex_9c.Def_IspAudit_Section2_l1
-- name    : IspAudit_Section2_l1
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-14T08:55:47.273665+00:00
-- url     : https://prove2.me/theorems/0e9cbd17-5a02-59a5-b0e2-eb83188f58a9
-- title:
--   The coefficient-sum norm of a polynomial
-- statement:
--   For $p \in \mathbb{C}[X]$ this definition introduces the plain coefficient sum
--
--   $$
--   \ell_1(p) \;=\; \sum_{j \in \operatorname{supp}(p)} \bigl\lvert p_j \bigr\rvert ,
--   $$
--
--   where $p_j$ is the coefficient of $X^{j}$ and $\operatorname{supp}(p)$ is the set of exponents with nonzero coefficient.
--
--   The quantity is the crude cost of a polynomial: it counts how much coefficient mass the polynomial carries, without regard to the degrees at which it sits. It is the constant that appears in the bound $\|\operatorname{aeval}(A,p)\| \le \ell_1(p)$ for a contraction $A$.
--
--   **Formalization Note** The definition is noncomputable because the sum runs over a `Finset` of exponents taken from the support of the polynomial; the summand is the norm of the coefficient as a complex number.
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

noncomputable def l1 (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, ‖p.coeff j‖

end IspAudit.Section2


