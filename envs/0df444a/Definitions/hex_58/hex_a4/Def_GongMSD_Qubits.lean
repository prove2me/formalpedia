-- Prove2me | Definitions.hex_58.hex_a4.Def_GongMSD_Qubits
-- name    : GongMSD_Qubits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:07.888892+00:00
-- url     : https://prove2.me/theorems/58a4b1eb-ef8f-521e-9a07-12b64dcc18f8
-- title:
--   Qubit Paulis, the Clifford hierarchy $\mathcal C_\ell$ (with $\mathcal C_0=U(1)I$), Clifford equivalence, diagonal phase gates, $\mathrm{TOF}^\#$ and ancilla-free $T$ count
-- statement:
--   Qubits are labelled by a finite type $\iota$; the computational basis is $\{0,1\}^\iota$. $X^a|y\rangle=|y+a\rangle$, $Z^b|x\rangle=(-1)^{b\cdot x}|x\rangle$. The Clifford hierarchy [GC99]: $\mathcal C_1=\{cX^aZ^b:|c|=1\}$, $\mathcal C_{k+1}=\{U\text{ unitary}: UPU^\dagger\in\mathcal C_k\ \forall P\in\mathcal C_1\}$ for $k\ge1$, and the boundary convention $\mathcal C_0=\{cI:|c|=1\}$ (used for "exactly level 0"). No index shift: $\mathcal C_2$ is the Clifford group, $\mathcal C_3\ni T,\mathrm{CCZ}$. $U$ is in exactly level $\ell$ if $U\in\mathcal C_\ell$ and, for $\ell\ge1$, $U\notin\mathcal C_{\ell-1}$. Definition 2.1: $U,V$ are Clifford equivalent if $U=CVC'$ with Cliffords $C,C'$.
--
--   Diagonal gates from exponents: $(-1)^{f}$, $e^{2\pi i p/N}$ ($N=4$: $i^p$; $N=8$: $e^{i\pi p/4}$). A diagonal-Clifford exponent mod $N\in\{4,8,16\}$ is $c_0+\tfrac N4\sum_j a_jw_j+\tfrac N2\sum_{j,l}b_{jl}w_jw_l$. $\mathrm{CCZ}=(-1)^{x_1x_2x_3}$, $\mathrm{TOF}^\#=(-1)^{x_1x_2x_3+x_3x_4x_5}$ (Eq. (2)). Ancilla-free $\{\mathrm{CNOT},S,T\}$ circuits and the least number of $T$ gates among those whose matrix is $U$ ([CH17]; $T^\dagger=S^3T$ costs one $T$).
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Sec. 2.1 and Definition 2.1, pp. 10-11

import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-!
# Qubit registers, Paulis, the Clifford hierarchy and diagonal phase gates

Gong, Pattison, Rall, Wills, *Magic State Distillation via Codes over Binary Extension Fields*,
arXiv:2608.09727v1, Sec. 2.1 (pp. 10-11), Definition 2.1 (p. 10).

* A register of qubits labelled by a finite type `ι` has computational basis `ι → ZMod 2`;
  operators are complex matrices indexed by bit strings.
* `pauliGroup ι` is `{c · X^a Z^b : |c| = 1}` (`C_1`), `cliffordLevel ι (k+2)` is
  `{U unitary : U P U† ∈ C_{k+1} for all P ∈ C_1}` [GC99], and `cliffordLevel ι 0` is the boundary
  convention `C_0 = U(1)·I` (scalars), used by "exactly level 0" in Theorems 3.6 and 3.9.
  `cliffordLevel ι l` is the paper's `C_l` (level `l`, no index shift: `C_2` is the Clifford group,
  `C_3` contains `T`, `CCZ`).
* A gate lies in *exactly* level `l` if it is in `C_l` and, for `l ≥ 1`, not in `C_{l-1}`.
* Definition 2.1: `U`, `V` are Clifford equivalent if `U = C V C'` for Cliffords `C`, `C'`.
* Diagonal gates with phases `(-1)^f`, `i^f`, `e^{iπ f/4}`, `e^{iπ f/8}` from exponents in
  `ZMod 2`, `ZMod 4`, `ZMod 8`, `ZMod 16`; a diagonal-Clifford exponent modulo `N ∈ {4, 8, 16}` is
  `c₀ + (N/4)·Σ_j a_j w_j + (N/2)·Σ_{j,l} b_{jl} w_j w_l` (products of `S`-type and `CZ` gates and a
  global phase, App. A, Sec. 4.1).
* `TOF#` (Eq. (2)), `CCZ`, and ancilla-free `{CNOT, S, T}` circuits with their `T` count ([CH17],
  p. 11).
-/

/-- Computational basis of qubits labelled by `ι`. -/
abbrev QBits (ι : Type*) := ι → ZMod 2

/-- Operators on qubits labelled by `ι`. -/
abbrev QOp (ι : Type*) [Fintype ι] := Matrix (QBits ι) (QBits ι) ℂ

/-- The bit `b ∈ ZMod 2` read as the integer `0` or `1` in `ZMod N`. -/
def liftBit (N : ℕ) (b : ZMod 2) : ZMod N := (b.val : ZMod N)

/-- `(-1)^b`. -/
def sgn (b : ZMod 2) : ℂ := (-1 : ℂ) ^ b.val

/-- `X^a`: `X^a |y⟩ = |y + a⟩`. -/
def pauliX {ι : Type*} [Fintype ι] [DecidableEq ι] (a : QBits ι) : QOp ι :=
  Matrix.of fun x y => if x = y + a then 1 else 0

/-- `Z^b`: `Z^b |x⟩ = (-1)^{b·x} |x⟩`. -/
def pauliZ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : QBits ι) : QOp ι :=
  Matrix.diagonal fun x => sgn (∑ i, b i * x i)

/-- The `ι`-qubit Pauli group with all unit-modulus phases, `C_1`. -/
def pauliGroup (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (QOp ι) :=
  {U | ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ a b : QBits ι, U = c • (pauliX a * pauliZ b)}

/-- Scalars `U(1)·I`, the boundary convention `C_0`. -/
def scalarOps (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (QOp ι) :=
  {U | ∃ c : ℂ, ‖c‖ = 1 ∧ U = c • (1 : QOp ι)}

/-- The Clifford hierarchy: `cliffordLevel ι l = C_l` (no index shift), with `C_0 = U(1)·I`,
`C_1` the Pauli group and `C_{k+2} = {U unitary : ∀ P ∈ C_1, U P U† ∈ C_{k+1}}`. -/
def cliffordLevel (ι : Type*) [Fintype ι] [DecidableEq ι] : ℕ → Set (QOp ι)
  | 0 => scalarOps ι
  | 1 => pauliGroup ι
  | k + 2 => {U | U ∈ Matrix.unitaryGroup (QBits ι) ℂ ∧
      ∀ P ∈ pauliGroup ι, U * P * star U ∈ cliffordLevel ι (k + 1)}

/-- `U` lies in *exactly* the `l`-th level: `U ∈ C_l` and, if `l ≥ 1`, `U ∉ C_{l-1}`. -/
def InExactLevel {ι : Type*} [Fintype ι] [DecidableEq ι] (U : QOp ι) (l : ℕ) : Prop :=
  U ∈ cliffordLevel ι l ∧ ∀ j : ℕ, l = j + 1 → U ∉ cliffordLevel ι j

/-- Clifford unitaries `C_2`. -/
def IsClifford {ι : Type*} [Fintype ι] [DecidableEq ι] (U : QOp ι) : Prop :=
  U ∈ cliffordLevel ι 2

/-- Definition 2.1 (Clifford equivalence): `U = C V C'` for Clifford unitaries `C`, `C'`. -/
def CliffordEquivalent {ι : Type*} [Fintype ι] [DecidableEq ι] (U V : QOp ι) : Prop :=
  ∃ C C' : QOp ι, IsClifford C ∧ IsClifford C' ∧ U = C * V * C'

/-- Diagonal gate `Σ_x φ(x) |x⟩⟨x|`. -/
def diagGate {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : QBits ι → ℂ) : QOp ι :=
  Matrix.diagonal φ

/-- Real-phase diagonal gate `|x⟩ ↦ (-1)^{f(x)} |x⟩`. -/
def signGate {ι : Type*} [Fintype ι] [DecidableEq ι] (f : QBits ι → ZMod 2) : QOp ι :=
  diagGate fun x => sgn (f x)

/-- The phase `e^{2πi v/N}` of an exponent `v ∈ ZMod N`. -/
def rootPhase (N : ℕ) (v : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (v.val : ℂ) / (N : ℂ))

/-- Diagonal gate `|x⟩ ↦ e^{2πi p(x)/N} |x⟩` (for `N = 4`: `i^p`; `N = 8`: `e^{iπp/4}`). -/
def phaseGate {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (p : QBits ι → ZMod N) :
    QOp ι :=
  diagGate fun x => rootPhase N (p x)

/-- A diagonal-Clifford exponent modulo `N` (`N = 4, 8, 16`) on the bits `w : β → ZMod 2`:
`c(w) = c₀ + (N/4)·Σ_j a_j w_j + (N/2)·Σ_{j,l} b_{jl} w_j w_l` (global phase, `S`-type and `CZ`
gates). For `N = 4` this is `c₀ + Σ a_j w_j + 2 Σ b_{jl} w_j w_l`; for `N = 8` (Sec. 4.1) it is
`c₀ + 2 Σ a_j w_j + 4 Σ b_{jl} w_j w_l`. -/
def IsDiagCliffordExp {β : Type*} [Fintype β] (N : ℕ) (c : (β → ZMod 2) → ZMod N) : Prop :=
  ∃ (c₀ : ZMod N) (a : β → ZMod N) (b : β → β → ZMod N), ∀ w : β → ZMod 2,
    c w = c₀ + ((N / 4 : ℕ) : ZMod N) * ∑ j, a j * liftBit N (w j) +
      ((N / 2 : ℕ) : ZMod N) * ∑ j, ∑ l, b j l * liftBit N (w j) * liftBit N (w l)

/-- The 3-qubit `CCZ` gate, `(-1)^{x₀x₁x₂}`. -/
def cczGate : QOp (Fin 3) := signGate fun x => x 0 * x 1 * x 2

/-- `TOF#₁₂₃₄₅ = Σ_x (-1)^{x₁x₂x₃ + x₃x₄x₅} |x⟩⟨x|` (Eq. (2)), qubits `0,…,4` for `1,…,5`. -/
def tofSharp : QOp (Fin 5) := signGate fun x => x 0 * x 1 * x 2 + x 2 * x 3 * x 4

/-- Gates of ancilla-free `{CNOT, S, T}` circuits ([CH17], p. 11). -/
inductive CSTGate (ι : Type*)
  | cnot (c t : ι)
  | sGate (q : ι)
  | tGate (q : ι)

/-- The matrix of a `{CNOT, S, T}` gate: `CNOT_{c→t}|x⟩ = |x + x_c e_t⟩`, `S = diag(1, i)`,
`T = diag(1, e^{iπ/4})`. -/
def CSTGate.mat {ι : Type*} [Fintype ι] [DecidableEq ι] : CSTGate ι → QOp ι
  | .cnot c tg => Matrix.of fun x y => if x = Function.update y tg (y tg + y c) then 1 else 0
  | .sGate q => diagGate fun x => if x q = 1 then Complex.I else 1
  | .tGate q => diagGate fun x => if x q = 1 then rootPhase 8 1 else 1

/-- A circuit is well formed when no `CNOT` has equal control and target. -/
def CSTGate.WellFormed {ι : Type*} : CSTGate ι → Prop
  | .cnot c tg => c ≠ tg
  | _ => True

/-- Whether a gate is a `T` gate. -/
def CSTGate.isT {ι : Type*} : CSTGate ι → Bool
  | .tGate _ => true
  | _ => false

/-- The ancilla-free `T` count of `U` ([CH17], p. 11): the least number of `T` gates in a
well-formed `{CNOT, S, T}` circuit on the same qubits whose matrix is `U` (`T† = S³T` costs one
`T`); `⊤` if there is none. -/
def ancillaFreeTCount {ι : Type*} [Fintype ι] [DecidableEq ι] (U : QOp ι) : ℕ∞ :=
  ⨅ (l : List (CSTGate ι)) (_ : ∀ g ∈ l, g.WellFormed) (_ : (l.map CSTGate.mat).prod = U),
    ((l.filter CSTGate.isT).length : ℕ∞)

end GongMSD


