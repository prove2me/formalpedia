-- Prove2me | Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli
-- name    : CatalyticQEC_Pauli
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:41.380592+00:00
-- url     : https://prove2.me/theorems/a1e0028b-9a2b-5637-8cdb-e6b53d86b264
-- title:
--   The Pauli map N : (Z₂)^{2n} → Πⁿ (N(1|1) = Y), phase classes, two-register Paulis
-- statement:
--   The qubit register $\iota$ has computational basis $|a\rangle$, $a:\iota\to\mathbb Z_2$; operators are matrices indexed by basis labels.
--
--   - `pauliX`, `pauliZ`, `pauliY` $=\begin{pmatrix}0&-i\\ i&0\end{pmatrix}$ (p. 3).
--   - `pauli1 z x` $=N(z|x)$: $00\mapsto I$, $01\mapsto X$, $11\mapsto Y$, $10\mapsto Z$ (p. 4).
--   - `pauliN u` $=N_u=N_{u_1}\otimes\cdots\otimes N_{u_n}$ (p. 5).
--   - `PhaseEq A B`: $[A]=[B]$, i.e. $A=\beta B$ with $|\beta|=1$ (p. 3).
--   - `pauli2 (w, b)` $=N_w\otimes N_b$ on Alice's and Bob's registers (the operator $N_{w'}$ of a row $w'$ of $H_{\mathrm{aug}}=(H,B)$), and `sp2` the symplectic product on the two-register space.
-- source:
--   arXiv:quant-ph/0608027v2, Sec. 1.1-1.2 (pp. 3-5)

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic

/-!
# The Pauli map `N : (Z₂)^{2n} → Πⁿ` and phase classes

Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2,
Sec. 1.1-1.2 (pp. 3-5).

The qubit space of the register `ι` is `ℂ^{Bits ι}`: computational basis `|a⟩`, `a : ι → Z₂`, with
`a i` the state of qubit `i`. Operators are matrices indexed by basis labels (entry `(a, b)` is
`⟨a|A|b⟩`). `N(0|0) = I`, `N(0|1) = X`, `N(1|1) = Y = (0 -i; i 0)`, `N(1|0) = Z` (p. 4) and
`N_u = N_{u_1} ⊗ ⋯ ⊗ N_{u_n}` (p. 5).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- Operators on the qubit register `ι`. -/
abbrev Op (ι : Type) := Matrix (Bits ι) (Bits ι) ℂ

/-- Pauli `X = (0 1; 1 0)`. -/
def pauliX : Matrix (ZMod 2) (ZMod 2) ℂ := fun a b => if a = b then 0 else 1

/-- Pauli `Z = (1 0; 0 -1)`. -/
def pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ := fun a b => if a = b then (if a = 0 then 1 else -1) else 0

/-- Pauli `Y = (0 -i; i 0)` (p. 3), i.e. `Y|0⟩ = i|1⟩`, `Y|1⟩ = -i|0⟩`. -/
def pauliY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  fun a b => if a = b then 0 else (if a = 0 then -Complex.I else Complex.I)

/-- The single-qubit map `N(z|x)` of p. 4: `00 ↦ I`, `01 ↦ X`, `11 ↦ Y`, `10 ↦ Z`. -/
def pauli1 (z x : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if z = 0 then (if x = 0 then 1 else pauliX) else (if x = 0 then pauliZ else pauliY)

/-- The `n`-qubit Pauli matrix `N_u = N_{u_1} ⊗ ⋯ ⊗ N_{u_n}` for `u = (z|x)` (p. 5). -/
def pauliN {ι : Type} [Fintype ι] (u : SympVec ι) : Op ι :=
  fun a b => ∏ i, pauli1 (u.1 i) (u.2 i) (a i) (b i)

/-- Phase equivalence `[A] = [B]`: `A = βB` for some `β ∈ ℂ` with `|β| = 1` (p. 3). -/
def PhaseEq {α β : Type} (A B : Matrix α β ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ A = c • B

/-- Pauli operators on two registers (Alice's `ι` and Bob's `κ`): `N_{(w, b)} = N_w ⊗ N_b`, i.e.
`N_{w'}` for the concatenated vector `w' ∈ (Z₂)^{2(n+c)}` of `H_aug = (H, B)` (p. 14-15). -/
def pauli2 {ι κ : Type} [Fintype ι] [Fintype κ] (p : SympVec ι × SympVec κ) :
    Matrix (Bits ι × Bits κ) (Bits ι × Bits κ) ℂ :=
  pauliN p.1 ⊗ₖ pauliN p.2

/-- Symplectic product on the two-register space `(Z₂)^{2(n+c)}`. -/
def sp2 {ι κ : Type} [Fintype ι] [Fintype κ] (p q : SympVec ι × SympVec κ) : ZMod 2 :=
  sp p.1 q.1 + sp p.2 q.2

end CatalyticQEC


