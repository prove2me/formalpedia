-- Prove2me | Definitions.hex_a8.hex_cd.Def_SpectralAmpFQ_Registers
-- name    : SpectralAmpFQ_Registers
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:32.017508+00:00
-- url     : https://prove2.me/theorems/a8cd8a80-3661-53c3-9892-d3272c987dd3
-- title:
--   $\eta$-electron register space and single-electron operators $A_j$ acting on electron $j$
-- statement:
--   In first quantization each of the $\eta$ electrons has a momentum register with basis $|p\rangle$, $p\in G$. The register space is the full tensor product $(\mathbb C^G)^{\otimes\eta}$, with basis labels $x:\{1,\dots,\eta\}\to G$. For a single-electron operator $A:\mathbb C^T\to\mathbb C^S$ ($S,T$ finite sets of momenta), $A_j$ acts on electron $j$ and as the identity on the others: $\langle y|A_j|x\rangle=\langle y_j|A|x_j\rangle$ if $y_i=x_i$ for every $i\ne j$, and $0$ otherwise. The single-electron shift is $\sum_{p\in T,\,p-\nu\in S}|p-\nu\rangle\langle p|$.
--
--   **Formalization Note** Operators are complex matrices indexed by `Fin η → G`. With $S\neq T$ (used only for $\tilde X_{j,\nu}$), the other electrons are compared as momenta.
-- source:
--   arXiv:2607.15358v1, Section II.A, pp. 3-4

import Mathlib
import Definitions.hex_0f.hex_d2.Def_SpectralAmpFQ_Grid

set_option autoImplicit false

noncomputable section

/-!
# η-electron registers and single-electron operators

arXiv:2607.15358v1, Section II.A, p. 3-4 (first quantization: one momentum register per
electron, basis `|p⟩`, `p ∈ G`).

* `Reg η n = Fin η → G`: basis labels of the η-electron register space (the full, not
  antisymmetrized, tensor product `(ℂ^G)^{⊗η}`); operators are `Matrix (Reg η n) (Reg η n) ℂ`.
* `liftAt j A = A_j`: a single-electron operator `A : ℂ^T → ℂ^S` (`S T` finite sets of momenta)
  acting on electron `j` and as the identity on the other electrons:
  `⟨y| A_j |x⟩ = ⟨y_j|A|x_j⟩` if `y_i = x_i` for all `i ≠ j`, and `0` otherwise. With `S = T = G`
  this is `|p'⟩⟨p|_j`-notation of the paper; with `S ≠ T` it is a rectangular operator (all
  other electrons are compared as momenta).
* `shiftOp ν = Σ_{p ∈ T, p - ν ∈ S} |p - ν⟩⟨p|` (single electron).
-/

namespace SpectralAmpFQ

open Classical

/-- Basis labels of the η-electron register space: one momentum `p ∈ G` per electron. -/
abbrev Reg (η n : ℕ) := Fin η → ↥(gridG n)

/-- `A_j`: the single-electron operator `A` acting on electron `j` (identity on the others). -/
def liftAt {η : ℕ} {S T : Finset Mom} (j : Fin η) (A : Matrix S T ℂ) :
    Matrix (Fin η → S) (Fin η → T) ℂ :=
  fun y x => if ∀ i, i ≠ j → ((y i : Mom) = (x i : Mom)) then A (y j) (x j) else 0

/-- `Σ_{p ∈ T : p - ν ∈ S} |p - ν⟩⟨p|`. -/
def shiftOp {S T : Finset Mom} (ν : Mom) : Matrix S T ℂ :=
  fun a b => if (a : Mom) = (b : Mom) - ν then 1 else 0

end SpectralAmpFQ


