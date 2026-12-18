-- Prove2me | Definitions.hex_d0.hex_22.Def_BudgetWelfare_UtilDecomp
-- name    : BudgetWelfare_UtilDecomp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:12.013755+00:00
-- url     : https://prove2.me/theorems/d022dd50-4e08-5879-a6ac-b1a5f574a537
-- title:
--   Welfare-optimal decomposable allocations and UtilDecomp
-- statement:
--   $a$ is a **welfare-optimal decomposable allocation** for $P$ if $a \in \Delta(m-1)$ is decomposable and $w(a) \ge w(b)$ for every decomposable $b$. **UtilDecomp** is any mechanism that returns, on every profile, some welfare-optimal decomposable allocation (arbitrary fixed tie-breaking); `IsUtilDecomp A` says that $A$ is such a mechanism.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §5, p. 19 (PDF p. 20)

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable

namespace BudgetWelfare

/-- `a` is a **welfare-optimal decomposable allocation** for `P` (§5, p. 19, PDF p. 20;
Corollary 4): `a ∈ Δ(m−1)` is decomposable for `P` and `w(a) ≥ w(b)` for every decomposable
allocation `b` of `P`. -/
def IsWelfareOptDecomposable {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) : Prop :=
  a ∈ stdSimplex ℝ (Fin m) ∧ IsDecomposable P a ∧
    ∀ b, IsDecomposable P b → welfare P b ≤ welfare P a

/-- `A` is **a UtilDecomp mechanism** (§5, p. 19, PDF p. 20): on every profile it outputs some
decomposable allocation maximizing social welfare among decomposable allocations, with an
arbitrary but fixed tie-breaking rule. Results about UtilDecomp hold for every such `A`. -/
def IsUtilDecomp (A : Mechanism) : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 2 ≤ m → ∀ P : Profile n m, IsWelfareOptDecomposable P (A P)

end BudgetWelfare


