-- Prove2me | Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
-- name    : LatticeLindbladSim_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:21:42.475023+00:00
-- url     : https://prove2.me/theorems/6a12a1c1-0d82-569f-b6b1-a22de37f13f1
-- title:
--   Lattice Lindbladians, exp(t𝓛) and geometrically local circuits with ancilla reset (§2.1, pp. 2–3; Discussion, p. 28)
-- statement:
--   Objects of Section 2.1 (pp. 2–3). `opNorm M` is the operator norm (largest singular value). The system is $N=n+1$ qudits $\mathbb C^d$ with basis `Sys N d`; `embedEdge x h` places a two-site operator on sites $x,x+1$. `LindbladData n d` gives, for each of the $n$ edges, a local Hamiltonian $h_e$ and $d^4-1$ jump operators $L_{\alpha,e}$ (fewer jumps are padded with zeros); `Admissible` is Eq. (2): $h_e$ Hermitian, $\|h_e\|\le1$, $\sum_\alpha\|L_{\alpha,e}\|\le1$. `lindbladian D` is Eq. (1), $\mathcal L(X)=\sum_e(-i[h_e,X]+\sum_\alpha(LXL^\dagger-\tfrac12\{L^\dagger L,X\}))$; `lindbladExp D t` $=e^{t\mathcal L}$ (matrix exponential of the superoperator in the matrix-unit basis).
--
--   Geometrically local circuits (`LatticeCircuit N d`): each site holds its qudit and `A` ancilla qubits (`Reg N A`, `regDim`); an operation (`LocalOp`) is an arbitrary unitary on one register, an arbitrary unitary on two distinct registers at the same or adjacent sites, or the reset of one ancilla (trace out, prepare $|0\rangle$); a layer is a list of operations on pairwise disjoint registers. `channel` prepares all ancillas in $|0\rangle$, applies the operations layer by layer and traces out all ancillas; `gateCount` counts operations (resets included), `depth` counts layers, `A` is the number of ancillas per site. Resets implement the ancilla refreshing that the Discussion (p. 28) needs for $O(\mathrm{polylog})$ ancillas per site.
-- source:
--   arXiv:2609.36203v1, Section 2.1, Eqs. (1)–(3), pp. 2–3; Discussion, p. 28

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

/-!
# Lattice Lindbladians and geometrically local circuits

Definitions for *Near-optimal quantum simulation of lattice Lindbladian dynamics*
(Trivedi, Yu, Malz, arXiv:2609.36203v1), Section 2.1, pp. 2–3, and the Discussion, p. 28.

* `opNorm M` — operator norm (largest singular value) of a square complex matrix.
* `Sys N d` — computational basis of `N` qudits `(ℂ^d)^{⊗N}`; operators are matrices over it.
* `embedEdge x h` — the two-site operator `h` on `ℂ^d ⊗ ℂ^d` acting on sites `x, x+1`
  (0-based: site `x.castSucc` and `x.succ` of `Fin (n+1)`), identity elsewhere.
* `LindbladData n d` — a nearest-neighbour Lindbladian on `N = n + 1` sites: for each of the
  `n` edges a local Hamiltonian `h e` and `d⁴ − 1` jump operators `L e α` (a family of at most
  `d⁴ − 1` jumps is padded with zeros). `Admissible` is Eq. (2): `h e` Hermitian, `‖h e‖ ≤ 1`,
  `∑_α ‖L e α‖ ≤ 1`.
* `lindbladian D X = ∑_e (−i[h_e, X] + ∑_α (L X L† − ½{L†L, X}))` — Eq. (1).
* `superMat Φ` / `ofSuperMat M` — a superoperator as a matrix on `S × S` and back;
  `superExp t Φ = exp(tΦ)` is the superoperator exponential of a linear map `Φ` (basis
  independent; `superMat` reads `Φ` only on matrix units).
* Geometrically local circuits (`LatticeCircuit N d`): every site holds its qudit and `A`
  ancilla qubits (`Reg N A`); an operation is a unitary gate on one register, a unitary gate on
  two distinct registers at the same or at adjacent sites, or a reset of one ancilla qubit
  (trace it out and prepare `|0⟩`). A layer is a list of operations on pairwise disjoint
  registers. `channel` prepares all ancillas in `|0⟩`, applies the layers in order and traces
  out all ancillas. `gateCount` counts operations (resets included), `depth` counts layers and
  `A` is the number of ancilla qubits per site.

The diamond norm is the platform definition `RandomDimReduction.Channel.diamond` (unhalved,
`sup_{‖Y‖₁ ≤ 1} ‖(id ⊗ Φ)(Y)‖₁`, valued in `ℝ≥0∞`).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate ENNReal

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- Square complex matrices. -/
abbrev Op (ι : Type*) := Matrix ι ι ℂ

/-- Operator norm (largest singular value) of a square complex matrix. -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖

/-- Computational basis of `N` qudits of dimension `d`. -/
abbrev Sys (N d : ℕ) := Fin N → Fin d

/-- Computational basis of two qudits. -/
abbrev TwoSite (d : ℕ) := Fin d × Fin d

/-- A two-site operator acting on sites `x, x+1` of `N = n + 1` qudits (0-based sites
`x.castSucc`, `x.succ`), tensored with the identity on all other sites. -/
def embedEdge {n d : ℕ} (x : Fin n) (h : Op (TwoSite d)) : Op (Sys (n + 1) d) :=
  fun σ σ' => h (σ x.castSucc, σ x.succ) (σ' x.castSucc, σ' x.succ) *
    if ∀ y, y ≠ x.castSucc → y ≠ x.succ → σ y = σ' y then 1 else 0

/-- Data of a 1D nearest-neighbour Lindbladian on `N = n + 1` qudits (Eq. (1)): for each edge
`e : Fin n` (joining 0-based sites `e`, `e + 1`) a local Hamiltonian and `d⁴ − 1` jump
operators (fewer jumps are padded with zero operators). -/
structure LindbladData (n d : ℕ) where
  /-- local Hamiltonian `h_e` on the two sites of edge `e` -/
  h : Fin n → Op (TwoSite d)
  /-- jump operators `L_{α,e}`, `α < d⁴ − 1` -/
  L : Fin n → Fin (d ^ 4 - 1) → Op (TwoSite d)

/-- The standing assumptions (Eq. (2), p. 2): `h_e` Hermitian, `‖h_e‖ ≤ 1`,
`∑_α ‖L_{α,e}‖ ≤ 1` in operator norm. -/
def LindbladData.Admissible {n d : ℕ} (D : LindbladData n d) : Prop :=
  (∀ e, (D.h e).IsHermitian) ∧ (∀ e, opNorm (D.h e) ≤ 1) ∧
    (∀ e, ∑ α, opNorm (D.L e α) ≤ 1)

/-- The dissipator `D_L(X) = L X L† − ½ {L†L, X}`. -/
def dissipator {ι : Type*} [Fintype ι] (L X : Op ι) : Op ι :=
  L * X * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * X + X * (Lᴴ * L))

/-- The lattice Lindbladian of Eq. (1):
`𝓛(X) = ∑_e (−i[h_e, X] + ∑_α D_{L_{α,e}}(X))`, operators embedded on the two sites of `e`. -/
def lindbladian {n d : ℕ} (D : LindbladData n d) (X : Op (Sys (n + 1) d)) : Op (Sys (n + 1) d) :=
  ∑ e, ((-Complex.I) • (embedEdge e (D.h e) * X - X * embedEdge e (D.h e)) +
    ∑ α, dissipator (embedEdge e (D.L e α)) X)

/-- Matrix of a superoperator in the matrix-unit basis:
`(superMat Φ) (i, j) (k, l) = Φ(|k⟩⟨l|)_{ij}`. -/
def superMat {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Op ι → Op ι) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  fun p q => Φ (Matrix.single q.1 q.2 1) p.1 p.2

/-- The superoperator with matrix `M`: `(ofSuperMat M X)_{ij} = ∑_{k,l} M (i,j) (k,l) X_{kl}`. -/
def ofSuperMat {ι : Type*} [Fintype ι] (M : Matrix (ι × ι) (ι × ι) ℂ) : Op ι → Op ι :=
  fun X i j => ∑ k, ∑ l, M (i, j) (k, l) * X k l

/-- The superoperator exponential `exp(tΦ)` (power series of the matrix of `tΦ`). -/
def superExp {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) (Φ : Op ι → Op ι) :
    Op ι → Op ι :=
  ofSuperMat (NormedSpace.exp ((t : ℂ) • superMat Φ))

/-- `exp(t𝓛)` for the lattice Lindbladian of `D`. -/
def lindbladExp {n d : ℕ} (D : LindbladData n d) (t : ℝ) :
    Op (Sys (n + 1) d) → Op (Sys (n + 1) d) :=
  superExp t (lindbladian D)

/-! ## Geometrically local circuits -/

/-- Elementary registers: `(x, none)` is the qudit of site `x`, `(x, some k)` its `k`-th
ancilla qubit. -/
abbrev Reg (N A : ℕ) := Fin N × Option (Fin A)

/-- Local dimension of a register: `d` for a system qudit, `2` for an ancilla qubit. -/
def regDim (d : ℕ) {N A : ℕ} : Reg N A → ℕ
  | (_, none) => d
  | (_, some _) => 2

/-- Computational basis of all registers. -/
abbrev Conf (N A d : ℕ) := (r : Reg N A) → Fin (regDim d r)

/-- One operation of a geometrically local circuit. -/
inductive LocalOp (N A d : ℕ) where
  /-- an arbitrary unitary on one register -/
  | gate1 (r : Reg N A) (U : Matrix (Fin (regDim d r)) (Fin (regDim d r)) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin (regDim d r)) ℂ)
  /-- an arbitrary unitary on two distinct registers at the same or at adjacent sites -/
  | gate2 (r₁ r₂ : Reg N A) (hne : r₁ ≠ r₂)
      (hloc : r₁.1 = r₂.1 ∨ r₁.1.val + 1 = r₂.1.val ∨ r₂.1.val + 1 = r₁.1.val)
      (U : Matrix (Fin (regDim d r₁) × Fin (regDim d r₂)) (Fin (regDim d r₁) × Fin (regDim d r₂)) ℂ)
      (hU : U ∈ Matrix.unitaryGroup (Fin (regDim d r₁) × Fin (regDim d r₂)) ℂ)
  /-- reset of ancilla qubit `k` of site `x`: trace it out and prepare `|0⟩` -/
  | reset (x : Fin N) (k : Fin A)

/-- The registers an operation acts on. -/
def LocalOp.regs {N A d : ℕ} : LocalOp N A d → Finset (Reg N A)
  | .gate1 r _ _ => {r}
  | .gate2 r₁ r₂ _ _ _ _ => {r₁, r₂}
  | .reset x k => {(x, some k)}

/-- The matrix of a one-register gate on all registers. -/
def embed1 {N A d : ℕ} (r : Reg N A) (U : Matrix (Fin (regDim d r)) (Fin (regDim d r)) ℂ) :
    Op (Conf N A d) :=
  fun c c' => U (c r) (c' r) * if ∀ r', r' ≠ r → c r' = c' r' then 1 else 0

/-- The matrix of a two-register gate on all registers. -/
def embed2 {N A d : ℕ} (r₁ r₂ : Reg N A)
    (U : Matrix (Fin (regDim d r₁) × Fin (regDim d r₂)) (Fin (regDim d r₁) × Fin (regDim d r₂)) ℂ) :
    Op (Conf N A d) :=
  fun c c' => U (c r₁, c r₂) (c' r₁, c' r₂) *
    if ∀ r', r' ≠ r₁ → r' ≠ r₂ → c r' = c' r' then 1 else 0

/-- The basis state `|0⟩` of an ancilla qubit register. -/
def ancZero {N A d : ℕ} (x : Fin N) (k : Fin A) : Fin (regDim d ((x, some k) : Reg N A)) :=
  ⟨0, by simp [regDim]⟩

/-- Reset of ancilla `(x, k)`: `ρ ↦ |0⟩⟨0|_{(x,k)} ⊗ tr_{(x,k)} ρ`. -/
def resetMap {N A d : ℕ} (x : Fin N) (k : Fin A) (ρ : Op (Conf N A d)) : Op (Conf N A d) :=
  fun c c' =>
    if c (x, some k) = ancZero x k ∧ c' (x, some k) = ancZero x k then
      ∑ v : Fin (regDim d ((x, some k) : Reg N A)),
        ρ (Function.update c (x, some k) v) (Function.update c' (x, some k) v)
    else 0

/-- The action of one operation on density operators of all registers. -/
def LocalOp.apply {N A d : ℕ} : LocalOp N A d → Op (Conf N A d) → Op (Conf N A d)
  | .gate1 r U _, ρ => embed1 r U * ρ * (embed1 r U)ᴴ
  | .gate2 r₁ r₂ _ _ U _, ρ => embed2 r₁ r₂ U * ρ * (embed2 r₁ r₂ U)ᴴ
  | .reset x k, ρ => resetMap x k ρ

/-- A geometrically local circuit on `N` sites of qudits of dimension `d`, with `A` ancilla
qubits per site: a list of layers, each a list of operations on pairwise disjoint registers. -/
structure LatticeCircuit (N d : ℕ) where
  /-- ancilla qubits per site -/
  A : ℕ
  /-- the layers, applied in list order -/
  layers : List (List (LocalOp N A d))
  /-- operations in one layer act on pairwise disjoint registers -/
  disjoint : ∀ l ∈ layers, l.Pairwise fun o o' => Disjoint o.regs o'.regs

/-- System part of a register configuration. -/
def sysPart {N A d : ℕ} (c : Conf N A d) : Sys N d := fun x => c (x, none)

/-- Join a system configuration and an ancilla configuration. -/
def joinConf {N A d : ℕ} (σ : Sys N d) (a : Fin N × Fin A → Fin 2) : Conf N A d
  | (x, none) => σ x
  | (x, some k) => a (x, k)

/-- All ancillas in `|0⟩`. -/
def AncAllZero {N A d : ℕ} (c : Conf N A d) : Prop :=
  ∀ x k, c (x, some k) = ancZero x k

/-- The channel of a geometrically local circuit: prepare every ancilla in `|0⟩`, apply all
operations layer by layer, trace out every ancilla. -/
def LatticeCircuit.channel {N d : ℕ} (c : LatticeCircuit N d) (X : Op (Sys N d)) :
    Op (Sys N d) :=
  let ρ₀ : Op (Conf N c.A d) := fun b b' =>
    X (sysPart b) (sysPart b') * if AncAllZero b ∧ AncAllZero b' then 1 else 0
  let ρ := c.layers.flatten.foldl (fun ρ o => o.apply ρ) ρ₀
  fun σ σ' => ∑ a : Fin N × Fin c.A → Fin 2, ρ (joinConf σ a) (joinConf σ' a)

/-- Number of operations (gates and resets). -/
def LatticeCircuit.gateCount {N d : ℕ} (c : LatticeCircuit N d) : ℕ :=
  (c.layers.map List.length).sum

/-- Number of layers. -/
def LatticeCircuit.depth {N d : ℕ} (c : LatticeCircuit N d) : ℕ :=
  c.layers.length

end LatticeLindbladSim


