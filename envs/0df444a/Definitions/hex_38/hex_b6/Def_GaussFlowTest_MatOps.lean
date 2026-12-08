-- Prove2me | Definitions.hex_38.hex_b6.Def_GaussFlowTest_MatOps
-- name    : GaussFlowTest_MatOps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:25.183458+00:00
-- url     : https://prove2.me/theorems/38b6214b-abf1-5d89-91d7-910a0c543768
-- title:
--   Placing finite-dimensional operators on chosen copies of $H^{\otimes N}$ (ordinary tensor product), common kernels and fixed spaces
-- statement:
--   For a finite basis $\iota$, an operator on $H^{\otimes k}=\ell^2(\mathrm{Fin}\,k\to\iota)$ is a matrix indexed by $\mathrm{Fin}\,k\to\iota$.
--   - `placeMat e A` is the ordinary placement $A\otimes I$ of a $k$-copy operator on the copies $e(0),\dots,e(k-1)$ of $N$ copies; `onCopy a A` is $A^{(a)}$ (one-copy operator on copy $a$); `pairEmb a b` is the ordered pair of distinct copies $(a,b)$.
--   - `commonKer A` is the common kernel and `commonFix A` the common fixed space of a family of matrices, as closed subspaces of $\ell^2$.
--
--   **Formalization Note** Copies are 0-based. On a finite basis these sets are closed subspaces; span and closure only package them.
-- source:
--   arXiv:2609.40270v1, Definition D.8 (i)-(ii), pp. 34-35; Theorem E.8, p. 50

import Definitions.hex_8f.hex_1c.Def_GaussTesting_Ell2

/-!
# Placing finite-dimensional operators on some copies of `H^{⊗N}`

Yaghubi Rad, Puig, Hassanandani, Coffman, Eisert, Bravo-Prieto, Mele, arXiv:2609.40270v1,
Definition D.8 (i)-(ii), pp. 34-35 ("`γ_{µ,a}` is Majorana operator `µ` acting on copy `a` of the
ordinary Hilbert-space tensor product"; "Λ_{a,b} applies the two-copy operator … to copies `a, b`
and the identity to all other copies"), Theorem E.8 (`H_j^{(a)}`, p. 50).

**Formalization Note.** For a finite basis `ι` an operator on `H^{⊗k} = ℓ²(Fin k → ι)` is a matrix
indexed by `Fin k → ι`. The ordinary (ungraded) placement on the copies `e(0), …, e(k−1)` of `N`
copies tensors it with the identity on the remaining copies. Copies are 0-based.
-/

namespace GaussFlowTest

open GaussTesting

open Classical in
/-- The ordinary placement `A ⊗ I` of a `k`-copy operator `A` on the copies `e(0), …, e(k−1)` of `N`
copies: `(A ⊗ I)_{x,y} = A_{x∘e, y∘e}` if `x` and `y` agree off the range of `e`, else `0`. -/
noncomputable def placeMat {ι : Type*} {k N : ℕ} (e : Fin k ↪ Fin N)
    (A : Matrix (Fin k → ι) (Fin k → ι) ℂ) : Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  fun x y => if (∀ c, c ∉ Set.range e → x c = y c) then A (x ∘ e) (y ∘ e) else 0

open Classical in
/-- A one-copy operator `A` acting on copy `a` of `N` copies, identity elsewhere (`A^{(a)}`). -/
noncomputable def onCopy {ι : Type*} {N : ℕ} (a : Fin N) (A : Matrix ι ι ℂ) :
    Matrix (Fin N → ι) (Fin N → ι) ℂ :=
  fun x y => if (∀ c, c ≠ a → x c = y c) then A (x a) (y a) else 0

/-- The embedding `Fin 2 ↪ Fin N`, `0 ↦ a`, `1 ↦ b`, of an ordered pair of distinct copies. -/
def pairEmb {N : ℕ} (a b : Fin N) (h : a ≠ b) : Fin 2 ↪ Fin N :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- The common kernel of a family of matrices, as a closed subspace of `ℓ²`.

**Formalization Note.** On a finite basis the set is already a closed subspace; span and closure only
package it. -/
noncomputable def commonKer {α β : Type*} [Fintype α] (A : β → Matrix α α ℂ) :
    ClosedSubmodule ℂ (Ell2 α) :=
  (Submodule.span ℂ {f : Ell2 α | ∀ b, (A b).mulVec (fun x => f x) = 0}).closure

/-- The vectors fixed by every matrix of a family, as a closed subspace of `ℓ²` (finite basis). -/
noncomputable def commonFix {α β : Type*} [Fintype α] (A : β → Matrix α α ℂ) :
    ClosedSubmodule ℂ (Ell2 α) :=
  (Submodule.span ℂ {f : Ell2 α | ∀ b, (A b).mulVec (fun x => f x) = fun x => f x}).closure

end GaussFlowTest


