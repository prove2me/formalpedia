-- Prove2me | Definitions.hex_bb.hex_13.Def_PantheonSep_ConjIsometry
-- name    : PantheonSep_ConjIsometry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:41:43.333648+00:00
-- url     : https://prove2.me/theorems/bb13a0d8-c910-5b97-9f54-1b74640d457b
-- title:
--   The antisymmetric isometry $V=\sum_x|\bar x\rangle\langle x|$ and the tensor power $U^{\otimes(d-1)}$
-- statement:
--   For $d\ge1$ and $x\in[d]$, $|\bar x\rangle:=\frac1{\sqrt{(d-1)!}}\sum_{\pi\in S_d,\ \pi(d)=x}\operatorname{sign}(\pi)\,|\pi(1),\dots,\pi(d-1)\rangle$ in $(\mathbb C^d)^{\otimes(d-1)}$, and $V:=\sum_{x\in[d]}|\bar x\rangle\langle x|$. For a $d\times d$ matrix $U$, $U^{\otimes(d-1)}$ has entries $\prod_{i}U_{y_i,x_i}$.
--
--   **Formalization Note** $d=m+1$; $[d]$ is `Fin (m+1)` (0-based), the paper's position $d$ is `Fin.last m` and its positions $1,\dots,d-1$ are `Fin.castSucc 0, …, Fin.castSucc (m-1)`; a basis state of $(\mathbb C^d)^{\otimes(d-1)}$ is a function `Fin m → Fin (m+1)`.
-- source:
--   Aaronson, Bouland, Docter, Nehoran, arXiv:2609.38704v1, Section 4, p. 13

import Mathlib

set_option autoImplicit false

/-!
# The antisymmetric isometry `V` and the tensor power `U^{⊗(d-1)}` (Section 4)

Aaronson, Bouland, Docter, Nehoran, arXiv:2609.38704v1, Section 4 (p. 13): for `x ∈ [d]`,
`|x̄⟩ := (1/√((d−1)!)) ∑_{π ∈ S_d, π(d) = x} sign(π) |π(1), …, π(d−1)⟩`, and
`V := ∑_{x ∈ [d]} |x̄⟩⟨x|`, a map `ℂ^d → (ℂ^d)^{⊗(d−1)}`.

Conventions. `d = m + 1` with `m ≥ 0` (so `d ≥ 1` and no truncated subtraction); `[d]` is
`Fin (m+1)`, 0-based, with the paper's last position `d` as `Fin.last m` and its positions
`1, …, d−1` as `Fin.castSucc 0, …, Fin.castSucc (m-1)`. A basis state of `(ℂ^d)^{⊗(d−1)}` is a
function `Fin m → Fin (m+1)`.
-/

namespace PantheonSep

open scoped Matrix

open scoped Classical in
/-- The isometry `V = ∑_x |x̄⟩⟨x| : ℂ^d → (ℂ^d)^{⊗(d−1)}`, `d = m + 1`: the entry in row
`ys = (y_1, …, y_{d−1})` and column `x` is `(1/√((d−1)!)) ∑_{π(d) = x, π(i) = y_i} sign π`. -/
noncomputable def antisymIso (m : ℕ) : Matrix (Fin m → Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun ys x => ((1 / Real.sqrt (m.factorial : ℝ) : ℝ) : ℂ) *
    ∑ π : Equiv.Perm (Fin (m + 1)),
      if π (Fin.last m) = x ∧ ∀ i : Fin m, ys i = π (Fin.castSucc i) then
        (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) else 0

/-- The tensor power `U^{⊗m}` of a `d × d` matrix, `d = m + 1`, on `(ℂ^d)^{⊗m}`:
`(U^{⊗m})_{ys, xs} = ∏_i U_{ys i, xs i}`. -/
def tensorPowMat (m : ℕ) (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin m → Fin (m + 1)) (Fin m → Fin (m + 1)) ℂ :=
  fun ys xs => ∏ i, U (ys i) (xs i)

end PantheonSep


