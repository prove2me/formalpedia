-- Prove2me | Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
-- name    : RealQT_rprodBlocks
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:29.765293+00:00
-- url     : https://prove2.me/theorems/3ced3560-dfcd-53f1-b474-73acdf0f9d0c
-- title:
--   Multi-block R-products in the party-wise layout
-- statement:
--   For $n$ subsystems with complex dimensions $d_i$ (real dimensions $2d_i$) and a partition of the subsystems into blocks, the **R-product of block matrices** $\tilde A_1,\dots,\tilde A_p$ (each a real matrix on its block, in the party-wise layout) is
--
--   $$
--   \tilde A_1\otimes_R\cdots\otimes_R\tilde A_p=\bar I^{(n)}_d\,\Big(\bigotimes_{K,s}\tilde A_s\Big)\,\bar I^{(n)}_d,\qquad \bar I^{(n)}_d=\bar I^{(n)}\otimes\mathbb 1_d,
--   $$
--
--   everything written in the party-wise layout $\bigotimes_i\mathbb R^{2d_i}$. The case of one block per subsystem is provided separately.
--
--   This is the iterated R-product $\otimes_R$ of Definition A.9 used in Corollaries A.12, A.13, A.15 and A.16.
--
--   **Formalization Note** The source writes iterated R-products without brackets. A single conjugation by $\bar I^{(n)}_d$ equals the iterated product of Definition A.9, because $\bar I^{(n)}(\bar I^{(k)}\otimes I^{\otimes(n-k)})=(\bar I^{(n)})^2=\bar I^{(n)}$ (Lemma B.7 and Proposition B.3); this is the reading adopted.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, S.I. A, Definition A.9 (eq. (30)), p. 29, as iterated in Corollaries A.12, A.13, A.15, A.16, pp. 31–36 (PDF pp. 29–36)

import Mathlib
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron

namespace RealQT

/-!
# Multi-block R-products in the party-wise layout

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Definition A.9 (eq. (30), p. 29) and its iterated use
`ρ₁ ⊗_R ρ₂ ⊗_R ⋯ ⊗_R ρ_p` in Corollaries A.12, A.13, A.15, A.16 (pp. 31–36).

For `n` subsystems with complex spaces `κ i` (real spaces `Fin 2 × κ i`) and a partition `b` of
the subsystems into blocks, the R-product of real block matrices `Ã_s` (block `s` in its party-wise
layout) is `Ī⁽ⁿ⁾_d (⊗_K over s of Ã_s) Ī⁽ⁿ⁾_d`, with everything in the party-wise layout
`⊗ᵢ ℝ^{2dᵢ}` and `Ī⁽ⁿ⁾_d = IbarPW (Fin n) κ`. `rprodPi` is the case of one block per subsystem.

**Formalization Note.** The source writes the iterated R-product without brackets. Conjugating once
by `Ī⁽ⁿ⁾_d` is the same as iterating Definition A.9, because `Ī⁽ⁿ⁾ (Ī⁽ᵏ⁾ ⊗ I^{⊗(n−k)}) = Ī⁽ⁿ⁾`
(Lemma B.7, (70a), with `(Ī⁽ⁿ⁾)² = Ī⁽ⁿ⁾`); this is the reading used here. The reordering of the
fold factors among the subsystems is explicit in the party-wise indexing.
-/

variable {n p : ℕ}

/-- The R-product of block matrices over the partition `b`: `Ī⁽ⁿ⁾_d (⊗_{K,s} Ã_s) Ī⁽ⁿ⁾_d`. -/
noncomputable def rprodBlocks {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (b : Fin n → Fin p)
    (A : ∀ s, Matrix (BlockSpace (fun i => Fin 2 × κ i) b s)
      (BlockSpace (fun i => Fin 2 × κ i) b s) ℝ) :
    Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
  IbarPW (Fin n) κ * blockKron b A * IbarPW (Fin n) κ

/-- The R-product of one real matrix per subsystem: `Ī⁽ⁿ⁾_d (Ã₁ ⊗_K ⋯ ⊗_K Ãₙ) Ī⁽ⁿ⁾_d`. -/
noncomputable def rprodPi {κ : Fin n → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (A : ∀ i, Matrix (Fin 2 × κ i) (Fin 2 × κ i) ℝ) :
    Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
  IbarPW (Fin n) κ * piKron A * IbarPW (Fin n) κ

end RealQT


