-- Prove2me | Definitions.hex_4c.hex_f3.Def_QSpeedupDepth_Restrictions
-- name    : QSpeedupDepth_Restrictions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:55.417395+00:00
-- url     : https://prove2.me/theorems/4cf39c50-575d-5744-a258-c1e84f4a7104
-- title:
--   Restrictions, restricted query weights W_i(π), the progress measure P(π) and the root-to-leaf path of a decision tree
-- statement:
--   A restriction $\pi\in\{0,1,\star\}^N$, $x_\pi$, consistency, and $\pi\cup\{x_i=b\}$ (§5). The restricted query weight $W_i(\pi)=0$ if $\pi$ fixes $i$ and $\mathbb E[W_i(x)\mid x\text{ consistent with }\pi]$ otherwise; $P(\pi)=\sum_iW_i(\pi)$; $A_\pi$ is $\eta$-regular when $W_i(\pi)\le\eta$ for all $i$ (§9.1). For a classical decision tree on $\{0,1\}^N$ (the published `QMAvsQCMAH.DTree (Fin N) α`), the root-to-leaf path followed by $x$, recorded as the restriction that fixes each queried coordinate to its value in $x$.
--
--   **Formalization Note** $\star$ is `none`. The restricted algorithm $A_\pi$ answers fixed coordinates itself, so its weight there is $0$ (p. 36).
-- source:
--   arXiv:2608.19158v1, §5 p. 14; §9.1 and Figure 3, pp. 35-36

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_21.hex_d5.Def_QMAvsQCMAH_DTree

set_option autoImplicit false

namespace QSpeedupDepth

/-! Restrictions, restricted query weights and classical decision trees (arXiv:2608.19158v1,
§5 "Restrictions" p. 14; §9.1 and Figure 3, pp. 35–36). -/

/-- A **restriction** `π ∈ {0,1,⋆}^N` (`none` is `⋆`). -/
abbrev Restr (N : ℕ) := Fin N → Option Bool

/-- The empty restriction `π = ⋆^N`. -/
def Restr.empty (N : ℕ) : Restr N := fun _ => none

/-- `x_π`: `(x_π)_i = π_i` if `π_i ≠ ⋆`, else `x_i`. -/
def Restr.apply {N : ℕ} (π : Restr N) (x : Cube N) : Cube N := fun i => (π i).getD (x i)

/-- `x` is consistent with `π`: `x_π = x`. -/
def Restr.Consistent {N : ℕ} (π : Restr N) (x : Cube N) : Prop := π.apply x = x

/-- `π ∪ {x_i = b}`. -/
def Restr.extend {N : ℕ} (π : Restr N) (i : Fin N) (b : Bool) : Restr N :=
  Function.update π i (some b)

namespace ParallelQueryAlg

variable {N t d : ℕ}

open Classical in
/-- **Restricted query weight** `W_i(π)` (§9.1, pp. 35–36): `0` if `π` fixes `i` (the restricted
algorithm `A_π` answers fixed coordinates itself), otherwise `E_x[W_i(x) | x consistent with π]`. -/
noncomputable def Wpi (A : ParallelQueryAlg N t d) (π : Restr N) (i : Fin N) : ℝ :=
  if (π i).isSome then 0 else
    (∑ x ∈ Finset.univ.filter (fun x => π.Consistent x), A.W i x) /
      ((Finset.univ.filter (fun x : Cube N => π.Consistent x)).card : ℝ)

/-- The progress measure `P(π) = Σ_i W_i(π)` (§9.1, p. 35). -/
noncomputable def Ppi (A : ParallelQueryAlg N t d) (π : Restr N) : ℝ := ∑ i, A.Wpi π i

/-- **`A_π` is η-regular** (Definition 4.1 for the restricted algorithm): `W_i(π) ≤ η` for all `i`. -/
def IsRegularAt (A : ParallelQueryAlg N t d) (π : Restr N) (η : ℝ) : Prop := ∀ i, A.Wpi π i ≤ η

end ParallelQueryAlg

/-- The root-to-leaf path followed by `x` in a classical decision tree (the published
`QMAvsQCMAH.DTree (Fin N) α`: `node i k` queries coordinate `i` and continues with `k (x i)`; depth =
number of queries on a longest path), recorded as the restriction fixing each queried coordinate to
its value in `x` (§9.1: "a random root-to-leaf path `π ∼ T` induced by a uniform random input"). -/
def treePath {N : ℕ} {α : Type} : QMAvsQCMAH.DTree (Fin N) α → Cube N → Restr N
  | .leaf _, _ => Restr.empty N
  | .node i k, x => Restr.extend (treePath (k (x i)) x) i (x i)

end QSpeedupDepth


