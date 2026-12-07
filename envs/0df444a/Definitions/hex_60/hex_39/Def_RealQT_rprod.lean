-- Prove2me | Definitions.hex_60.hex_39.Def_RealQT_rprod
-- name    : RealQT_rprod
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:07.756481+00:00
-- url     : https://prove2.me/theorems/60397809-4c02-56c5-9f24-7e96a57b7a85
-- title:
--   The R-product $\otimes_R$ and the RNQT composition rules
-- statement:
--   Let $\tilde A$ be a real $j$-fold matrix ($2^jd_A\times2^jd_A$) and $\tilde B$ a real $k$-fold matrix ($2^kd_B\times2^kd_B$). Their **R-product** (Definition A.9) is
--
--   $$
--   \tilde A\otimes_R\tilde B=\bar I^{(j+k)}_{d_Ad_B}\,(\tilde A\otimes_K\tilde B)\,\bar I^{(j+k)}_{d_Ad_B},\qquad \bar I^{(j+k)}_{d_Ad_B}=\bar I^{(j+k)}\otimes_K\mathbb 1_{d_A}\otimes_K\mathbb 1_{d_B},
--   $$
--
--   where the Kronecker product $\tilde A\otimes_K\tilde B$ is read with its $j+k$ phase factors gathered on the left (first those of $\tilde A$, then those of $\tilde B$). The **RNQT composition rules** (eq. (35)) are $\rho\,\otimes_{\mathrm R}\,\sigma:=2(\rho\otimes_R\sigma)$ for states and $E\otimes_{R^*}F:=E\otimes_R F$ for effects.
--
--   The R-product is the image of the complex Kronecker product under the $n$-fold standard mapping (Proposition A.10).
--
--   **Formalization Note** The reordering of the Kronecker product to the phase-left layout is an explicit named equivalence (`plEquiv`); the reordered Kronecker product is `kronPL`. The upright $\otimes_{\mathrm R}$ of (35a) and the italic $\otimes_R$ of (30) are distinct symbols in the PDF that its text layer renders identically.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, S.I. A, Definition A.9 (eq. (30)), p. 29, and eq. (35), p. 31 (PDF pp. 29, 31)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker

namespace RealQT

/-!
# The R-product `⊗_R` (Definition A.9) and the RNQT composition rules (eq. (35))

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Supplementary Information A, Definition A.9 (eq. (30)), p. 29,
and eq. (35) in the proof of Proposition 5, p. 31.

For a `j`-fold real matrix `Ã ∈ ℝ^{2ʲd_A×2ʲd_A}` and a `k`-fold real matrix `B̃ ∈ ℝ^{2ᵏd_B×2ᵏd_B}`,
`Ã ⊗_R B̃ := Ī⁽ʲ⁺ᵏ⁾_{d_A d_B} (Ã ⊗_K B̃) Ī⁽ʲ⁺ᵏ⁾_{d_A d_B}` with `Ī⁽ʲ⁺ᵏ⁾_{d_A d_B} = Ī⁽ʲ⁺ᵏ⁾ ⊗ 1_{d_A} ⊗ 1_{d_B}`,
the Kronecker product `Ã ⊗_K B̃` being read with its `j + k` phase factors gathered on the left.
The RNQT state and effect composition rules are `· ⊗_{R,upright} · := 2(· ⊗_R ·)` (35a) and
`· ⊗_{R*} · := · ⊗_R ·` (35b).

**Formalization Note.**
* Matrices are in the phase-left layout: a `j`-fold matrix is indexed by `(Fin j → Fin 2) × ιA`.
* `kronPL Ã B̃` is the Kronecker product `Ã ⊗_K B̃` reordered by the explicit equivalence
  `plEquiv`: `((ℝ²)^{⊗j} ⊗ ℂ-part_A) ⊗ ((ℝ²)^{⊗k} ⊗ ℂ-part_B) ≅ (ℝ²)^{⊗(j+k)} ⊗ (A-part ⊗ B-part)`,
  the `j` folds of `Ã` first, then the `k` folds of `B̃` (`phaseAppend`).
* The upright `⊗_R` of (35a) and the italic `⊗_R` of (30) are distinct symbols in the PDF; the
  text layer renders both as `⊗R`. Here they are `rnqtStateComp` and `rprod`.
-/

/-- Reordering of a Kronecker product of a `j`-fold and a `k`-fold matrix to the phase-left
layout of a `(j+k)`-fold matrix. -/
def plEquiv (j k : ℕ) (ιA ιB : Type*) :
    ((Fin j → Fin 2) × ιA) × ((Fin k → Fin 2) × ιB) ≃ (Fin (j + k) → Fin 2) × (ιA × ιB) :=
  (Equiv.prodProdProdComm _ _ _ _).trans ((phaseAppend j k).prodCongr (Equiv.refl _))

/-- The Kronecker product `Ã ⊗_K B̃` with its phase factors gathered on the left. -/
def kronPL {j k : ℕ} {ιA ιB : Type*}
    (A : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
    (B : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ) :
    Matrix ((Fin (j + k) → Fin 2) × (ιA × ιB)) ((Fin (j + k) → Fin 2) × (ιA × ιB)) ℝ :=
  Matrix.reindex (plEquiv j k ιA ιB) (plEquiv j k ιA ιB) (A ⊗ₖ B)

/-- The R-product `Ã ⊗_R B̃ = Ī⁽ʲ⁺ᵏ⁾_{d_A d_B} (Ã ⊗_K B̃) Ī⁽ʲ⁺ᵏ⁾_{d_A d_B}` (Definition A.9, eq. (30)). -/
noncomputable def rprod {j k : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB]
    (A : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
    (B : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ) :
    Matrix ((Fin (j + k) → Fin 2) × (ιA × ιB)) ((Fin (j + k) → Fin 2) × (ιA × ιB)) ℝ :=
  (Ibar (j + k) ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℝ)) * kronPL A B *
    (Ibar (j + k) ⊗ₖ (1 : Matrix (ιA × ιB) (ιA × ιB) ℝ))

/-- The RNQT state composition rule `ρ ⊗_{R,upright} σ := 2(ρ ⊗_R σ)` (eq. (35a)). -/
noncomputable def rnqtStateComp {j k : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB]
    (A : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
    (B : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ) :
    Matrix ((Fin (j + k) → Fin 2) × (ιA × ιB)) ((Fin (j + k) → Fin 2) × (ιA × ιB)) ℝ :=
  (2 : ℝ) • rprod A B

/-- The RNQT effect composition rule `E ⊗_{R*} F := E ⊗_R F` (eq. (35b)). -/
noncomputable def rnqtEffectComp {j k : ℕ} {ιA ιB : Type*} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB]
    (A : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
    (B : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ) :
    Matrix ((Fin (j + k) → Fin 2) × (ιA × ιB)) ((Fin (j + k) → Fin 2) × (ιA × ιB)) ℝ :=
  rprod A B

end RealQT


