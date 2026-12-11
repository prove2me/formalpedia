-- Prove2me | Definitions.hex_02.hex_8f.Def_QAlgorithms_OptimalQLSPPaper_EnlargedSystem
-- name    : QAlgorithms_OptimalQLSPPaper_EnlargedSystem
-- status  : Definition
-- author  : @Robin Kothari
-- created : 2026-12-10T22:46:24.113553+00:00
-- url     : https://prove2.me/theorems/028f5fff-78d5-55ba-8c52-ad64dd13492b
-- title:
--   Enlarged linear system: $T$, $F$, $L$, $Q$, $M$ (§2)
-- statement:
--   Paper-specific objects of §2: a $d$-sparse row-location function $\nu$ (distinct listed positions covering all nonzeros), the maps $T|j\rangle=d^{-1/2}\sum_{i\in\mathcal N(j)}|i\rangle|j\rangle$ and $F|i\rangle=|i\rangle\sum_{j\in\mathcal N(i)}\overline{A_{ij}}|j\rangle$ (Eqs. 11–12), the enlarged system $L=\begin{pmatrix}\mathbb 1/\sqrt2&-T/\sqrt2\\F^\dagger&0\end{pmatrix}$ (Eq. 22), the weights $q_{ij}=\sqrt{1+d|A_{ij}|^2}$, $Q=\mathrm{diag}(q)$ (Eqs. 30–31) and $M=L\,\mathrm{diag}(Q^{-1},\mathbb 1)$ (Eqs. 32–33).
--
--   Source: Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
noncomputable section

open scoped Matrix ComplexConjugate

namespace QAlgorithms.OptimalQLSPPaper

/-- arXiv:2609.35660v1, §2.1: the listed positions `𝒩(i) = {ν(i,1), …, ν(i,d)}` of row `i`
(0-based: `ν i : Fin d → Fin N`). -/
def rowSupport {N d : ℕ} (ν : Fin N → Fin d → Fin N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.image (ν i)

/-- arXiv:2609.35660v1, p. 1 and §2.1: `ν` is a `d`-sparse row-location function for `A`: the `d`
locations listed in each row are distinct and cover all nonzero entries of that row (they may
include zero entries). -/
def IsLocationFunction {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) :
    Prop :=
  (∀ i, Function.Injective (ν i)) ∧ ∀ i j, A i j ≠ 0 → j ∈ rowSupport ν i

/-- arXiv:2609.35660v1, Eq. (11): `T|j⟩ = (d^{-1/2} Σ_{i ∈ 𝒩(j)} |i⟩) ⊗ |j⟩`, a map
`ℂ^N → ℂ^N ⊗ ℂ^N`; the pair `(i, j)` indexes `|i⟩ ⊗ |j⟩`. -/
def enlT {N d : ℕ} (ν : Fin N → Fin d → Fin N) : Matrix (Fin N × Fin N) (Fin N) ℂ :=
  Matrix.of fun p j => if p.2 = j ∧ p.1 ∈ rowSupport ν j then ((Real.sqrt d : ℂ))⁻¹ else 0

/-- arXiv:2609.35660v1, Eq. (12): `F|i⟩ = |i⟩ ⊗ (Σ_{j ∈ 𝒩(i)} \overline{A_{ij}} |j⟩)`. -/
def enlF {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) :
    Matrix (Fin N × Fin N) (Fin N) ℂ :=
  Matrix.of fun p i => if p.1 = i ∧ p.2 ∈ rowSupport ν i then conj (A i p.2) else 0

/-- arXiv:2609.35660v1, Eq. (22): the enlarged
system `L = [[𝟙/√2, −T/√2], [F†, 0]]` on `(ℂ^N ⊗ ℂ^N) ⊕ ℂ^N`. -/
def enlL {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) :
    Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks (((Real.sqrt 2 : ℂ))⁻¹ • 1) (-(((Real.sqrt 2 : ℂ))⁻¹ • enlT ν))
    (enlF A ν)ᴴ 0

/-- arXiv:2609.35660v1, Eq. (30): the normalisation weights `q_{ij} = √(1 + d |A_{ij}|²)`. -/
def enlQweight {N : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (p : Fin N × Fin N) : ℝ :=
  Real.sqrt (1 + d * ‖A p.1 p.2‖ ^ 2)

/-- arXiv:2609.35660v1, Eq. (31): the diagonal operator `Q|i,j⟩ = q_{ij}|i,j⟩`. -/
def enlQ {N : ℕ} (d : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.diagonal fun p => (enlQweight d A p : ℂ)

/-- arXiv:2609.35660v1, Eqs. (32)–(33): `M = L · diag(Q⁻¹, 𝟙)`. -/
def enlM {N d : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (ν : Fin N → Fin d → Fin N) :
    Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ :=
  enlL A ν * Matrix.fromBlocks (Matrix.diagonal fun p => ((enlQweight d A p : ℂ))⁻¹) 0 0 1

end QAlgorithms.OptimalQLSPPaper


