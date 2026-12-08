-- Prove2me | Definitions.hex_a7.hex_be.Def_QReadingCap_Examples
-- name    : QReadingCap_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:48.968911+00:00
-- url     : https://prove2.me/theorems/a7be5a86-25e0-557c-aa98-c6c5749e3713
-- title:
--   Heisenberg–Weyl operators, qudit erasure and depolarizing memory cells, and the zero-error memory cell $\mathcal B_X=\{\mathcal M^1,\mathcal M^2\}$
-- statement:
--   - $X(k)|j\rangle=|k\oplus j\rangle$, $Z(l)|j\rangle=e^{i2\pi lj/d}|j\rangle$, $\sigma_{(k,l)}=X(k)Z(l)$, $(k,l)\in\{0,\dots,d-1\}^2$ (VI.18)–(VI.24).
--   - Erasure channel $Q^q(\rho)=(1-q)\rho\oplus q\operatorname{Tr}(\rho)|e\rangle\langle e|$ from $\mathbb C^d$ to $\mathbb C^d\oplus\mathbb C|e\rangle$ (VI.26); cell $\{Q^q(\sigma_w\cdot\sigma_w^\dagger)\}_w$ (Definition 12).
--   - Depolarizing channel $D^q(\rho)=(1-q)\rho+q\operatorname{Tr}(\rho)I/d$ (VI.28); cell $\{D^q(\sigma_w\cdot\sigma_w^\dagger)\}_w$ (Definition 13).
--   - $\mathcal M^x(\rho)=\sum_{j=1}^5A^x_j\rho A^{x\dagger}_j$ with $A^1=(|0\rangle\langle00|,|0\rangle\langle01|,|0\rangle\langle10|,\tfrac1{\sqrt2}|0\rangle\langle11|,\tfrac1{\sqrt2}|1\rangle\langle11|)$ and $A^2=(|+\rangle\langle00|,|+\rangle\langle01|,|1\rangle\langle1+|,\tfrac1{\sqrt2}|0\rangle\langle1-|,\tfrac1{\sqrt2}|1\rangle\langle1-|)$ (VII.1)–(VII.6).
--
--   **Formalization Note** The erasure output is indexed by `Option (Fin d)` (`none` is $|e\rangle$). The alphabet $\{1,2\}$ of $\mathcal B_X$ is `Fin 2` with $0\mapsto\mathcal M^1$, $1\mapsto\mathcal M^2$; two-qubit inputs are indexed by `Fin 2 × Fin 2`, first qubit on the left.
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Section VI-A (pp. 12–13, (VI.18)–(VI.28), Definitions 12–13) and Section VII-A (p. 15, (VII.1)–(VII.6))

import Mathlib
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3,
Section VI-A (pp. 12–13, (VI.18)–(VI.28), Definitions 12–13) and Section VII-A (p. 15,
(VII.1)–(VII.6)): the Heisenberg–Weyl operators, the qudit erasure and depolarizing memory cells,
and the two-qubit-to-qubit memory cell `B_X = {M¹, M²}` of the zero-error example.

* `shiftOp d k = X(k)`, `X(k)|j⟩ = |k ⊕ j⟩` (`⊕` addition mod `d`); `phaseOp d l = Z(l)`,
  `Z(l)|j⟩ = exp(i2πlj/d)|j⟩`; `hw d w = σ(k,l) = X(k) Z(l)` for `w = (k,l) ∈ {0,…,d−1}²`.
* `erasure q ρ = (1−q) ρ ⊕ q Tr(ρ) |e⟩⟨e|` on `ℂ^d → ℂ^d ⊕ ℂ|e⟩` (output index `Option (Fin d)`,
  `none` = the erasure flag `|e⟩`), Eq. (VI.26); `erasureCell d q = {Q^q(σ_w (·) σ_w†)}_w`,
  Eq. (VI.25).
* `depolarizing q ρ = (1−q) ρ + q Tr(ρ) I/d`, Eq. (VI.28); `depolarizingCell d q`, Eq. (VI.27).
* `sec7Kraus x j = A^x_j` of (VII.2)–(VII.6) and `sec7Cell x ρ = ∑_j A^x_j ρ (A^x_j)†`, (VII.1); the
  alphabet `X = {1, 2}` is `Fin 2`, with `0 ↦ M¹` and `1 ↦ M²`. Two-qubit inputs are indexed by
  `Fin 2 × Fin 2` (`|ab⟩`, first qubit on the left), outputs by `Fin 2`.
-/

open scoped Matrix ComplexConjugate

noncomputable section

namespace QReadingCap

attribute [local instance] Classical.propDecidable

/-- Cyclic shift `X(k)|j⟩ = |(k + j) mod d⟩`, Eq. (VI.18). -/
def shiftOp (d : ℕ) (k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if (i : ℕ) = ((j : ℕ) + (k : ℕ)) % d then 1 else 0

/-- Phase operator `Z(l)|j⟩ = exp(i2πlj/d)|j⟩`, Eq. (VI.19). -/
def phaseOp (d : ℕ) (l : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if i = j then
    Complex.exp (2 * Real.pi * Complex.I * (l : ℕ) * (j : ℕ) / d) else 0

/-- Heisenberg–Weyl operator `σ_w = σ(k,l) = X(k) Z(l)`, `w = (k,l)`, Eq. (VI.24). -/
def hw (d : ℕ) (w : Fin d × Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  shiftOp d w.1 * phaseOp d w.2

/-- Qudit erasure channel `Q^q(ρ) = (1−q) ρ + q Tr(ρ) |e⟩⟨e|`, Eq. (VI.26), with the erasure flag
`|e⟩` (index `none`) orthogonal to the input space `ℂ^d`. -/
def erasure (d : ℕ) (q : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℂ :=
  fun i j => match i, j with
    | some a, some b => (1 - q : ℂ) * ρ a b
    | none, none => (q : ℂ) * ρ.trace
    | _, _ => 0

/-- Qudit erasure memory cell `Q^q_X = {Q^q(σ_w (·) σ_w†)}_{w}`, `|X| = d²` (Definition 12). -/
def erasureCell (d : ℕ) (q : ℝ) : Cell (Fin d × Fin d) (Fin d) (Option (Fin d)) :=
  fun w ρ => erasure d q (hw d w * ρ * (hw d w)ᴴ)

/-- Qudit depolarizing channel `D^q(ρ) = (1−q) ρ + q Tr(ρ) I/d`, Eq. (VI.28) (`π = I/d`, extended
linearly). -/
def depolarizing (d : ℕ) (q : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (1 - q : ℂ) • ρ + ((q : ℂ) * ρ.trace / d) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Qudit depolarizing memory cell `D^q_X = {D^q(σ_w (·) σ_w†)}_{w}`, `|X| = d²` (Definition 13). -/
def depolarizingCell (d : ℕ) (q : ℝ) : Cell (Fin d × Fin d) (Fin d) (Fin d) :=
  fun w ρ => depolarizing d q (hw d w * ρ * (hw d w)ᴴ)

/-- One-qubit kets `|0⟩, |1⟩, |±⟩ = (|0⟩ ± |1⟩)/√2`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]
/-- `|1⟩`. -/
def ket1 : Fin 2 → ℂ := ![0, 1]
/-- `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
def ketPlus : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
/-- `|−⟩ = (|0⟩ − |1⟩)/√2`. -/
def ketMinus : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹]

/-- Two-qubit product ket `|u⟩ ⊗ |v⟩` (first qubit on the left). -/
def ket2 (u v : Fin 2 → ℂ) : Fin 2 × Fin 2 → ℂ := fun p => u p.1 * v p.2

/-- The operator `|u⟩⟨v| : ℂ⁴ → ℂ²` for a one-qubit `u` and a two-qubit `v`. -/
def outer21 (u : Fin 2 → ℂ) (v : Fin 2 × Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => u i * conj (v j)

/-- The Kraus operators `A^x_j` of (VII.2)–(VII.6) (`x = 0` is the paper's `1`, `x = 1` its `2`):
`A¹ = (|0⟩⟨00|, |0⟩⟨01|, |0⟩⟨10|, 2^{−1/2}|0⟩⟨11|, 2^{−1/2}|1⟩⟨11|)`,
`A² = (|+⟩⟨00|, |+⟩⟨01|, |1⟩⟨1+|, 2^{−1/2}|0⟩⟨1−|, 2^{−1/2}|1⟩⟨1−|)`. -/
def sec7Kraus : Fin 2 → Fin 5 → Matrix (Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => ![outer21 ket0 (ket2 ket0 ket0), outer21 ket0 (ket2 ket0 ket1),
      outer21 ket0 (ket2 ket1 ket0), (Real.sqrt 2 : ℂ)⁻¹ • outer21 ket0 (ket2 ket1 ket1),
      (Real.sqrt 2 : ℂ)⁻¹ • outer21 ket1 (ket2 ket1 ket1)]
  | 1 => ![outer21 ketPlus (ket2 ket0 ket0), outer21 ketPlus (ket2 ket0 ket1),
      outer21 ket1 (ket2 ket1 ketPlus), (Real.sqrt 2 : ℂ)⁻¹ • outer21 ket0 (ket2 ket1 ketMinus),
      (Real.sqrt 2 : ℂ)⁻¹ • outer21 ket1 (ket2 ket1 ketMinus)]

/-- The memory cell `B_X = {M¹, M²}` of Section VII-A, `M^x(ρ) = ∑_{j=1}^5 A^x_j ρ (A^x_j)†`,
Eq. (VII.1). -/
def sec7Cell : Cell (Fin 2) (Fin 2 × Fin 2) (Fin 2) :=
  fun x ρ => ∑ j, sec7Kraus x j * ρ * (sec7Kraus x j)ᴴ

end QReadingCap


