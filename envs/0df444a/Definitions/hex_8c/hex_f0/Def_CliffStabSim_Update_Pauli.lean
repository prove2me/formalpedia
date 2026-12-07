-- Prove2me | Definitions.hex_8c.hex_f0.Def_CliffStabSim_Update_Pauli
-- name    : CliffStabSim_Update_Pauli
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:19.731131+00:00
-- url     : https://prove2.me/theorems/8cf06c56-4261-5be5-8c4f-c5fe15613340
-- title:
--   Pauli group $\mathcal P_n$, Clifford group $\mathcal C^{(2)}$, group commutator, effective (anti)commutation and Born-rule measurement
-- statement:
--   Operators on $n$ qubits are complex $2^n\times2^n$ matrices indexed by the computational-basis strings $b\in\{0,1\}^n$; states are vectors $\psi\in\mathbb C^{2^n}$.
--
--   1. The **Pauli group** is $\mathcal P_n=\{\pm1,\pm i\}\times\{I,X,Y,Z\}^{\otimes n}$ (Eq. (1)); equivalently $A\in\mathcal P_n$ iff $A=i^kX^xZ^z$ for some $k$ and $x,z\in\{0,1\}^n$, since $Y=iXZ$. A Pauli has **weight** $|\operatorname{supp}x\cup\operatorname{supp}z|$, and $A$ is a **Pauli up to a phase** if $A=cX^xZ^z$ with $|c|=1$.
--   2. The **Clifford group** is the second level of the Clifford hierarchy (Eq. (2)): $U\in\mathcal C^{(2)}$ iff $UPU^\dagger\in\mathcal P_n$ for every $P\in\mathcal P_n$.
--   3. An operator $A$ **acts on** a set of qubits $S$ if it commutes with every single-qubit Pauli $X_q^aZ_q^b$ on every qubit $q\notin S$.
--   4. The **group commutator** of $A,B$ is $[A,B]:=ABA^\dagger B^\dagger$ (Eq. (19)). $A$ and $B$ **effectively commute** on $\psi$ if $[A,B]\psi=\psi$, and **effectively anticommute** if $[A,B]\psi=-\psi$ (Eqs. (20), (22)).
--   5. For generators $G_1',\dots,G_n'$, the **current group** is the group they generate, the **stabilizer subspace** is their common $+1$ eigenspace, and they **uniquely stabilize** $\psi\neq0$ if that subspace is the line $\mathbb C\psi$.
--   6. Measuring a Hermitian unitary $M$ on a normalized $\psi$ gives the outcome $m=(-1)^b$ with Born probability $\|\Pi_m(M)\psi\|^2$, where $\Pi_m(M)=(I+mM)/2$ (Eq. (146)), and leaves the state $\Pi_m(M)\psi/\|\Pi_m(M)\psi\|$.
--   7. For $m\in\mathbb F_2^n$, $\prod_{j=1}^nG_j'^{\,m_j}$ is the product in increasing $j$, and $(-1)^x$ is the sign of $x\in\mathbb F_2$.
--
--   These are the objects in which every statement of the mission is phrased.
--
--   **Formalization Note** Basis strings are `Fin n → ZMod 2`; $X^x$ and $Z^z$ are the published `GoodQLTC.pauliX`, `GoodQLTC.pauliZ`, and the weight is `GoodQLTC.pauliWeight`. The current group is written `curGroup G` (all products of the $G_j'$ and $G_j'^\dagger$; for unitaries this is the group generated). The Clifford condition implies $UU^\dagger=I$ (take $P=I$), so unitarity is not added. The post-measurement state is defined with a division by $\|\Pi_m(M)\psi\|$ and is only used for outcomes of nonzero probability.
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. II A, Eqs. (1)-(2), p. 3; Sec. III, Eqs. (19)-(23), pp. 4-5; Sec. VII A, Eq. (146), p. 22

import Mathlib
import Definitions.hex_2c.hex_16.Def_GoodQLTC_pauliX

open Matrix

/-!
Takada, Bartlett, Williamson, *Exact efficient simulation of noisy logical magic states using
Clifford stabilizers*, arXiv:2609.16929v1, Sec. II A (Eqs. (1)-(2)), Sec. III (Eqs. (19)-(23)),
Sec. VII A (Eq. (146)), pp. 3-5, 22: operators on `n` qubits, the Pauli group with phases, the
Clifford group, the group commutator, effective (anti)commutation on a state, the group generated
by a list of generators, unique stabilization, and projective (Born-rule) measurement.
-/

namespace CliffStabSim.Update

/-- Operators on `n` qubits: complex matrices indexed by computational-basis strings
`b ∈ {0,1}^n`, i.e. operators on `(ℂ²)^{⊗n} = ℂ^{2^n}`. -/
abbrev Op (n : ℕ) : Type := Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ

/-- State vectors on `n` qubits (functions on computational-basis strings). -/
abbrev Vec (n : ℕ) : Type := (Fin n → ZMod 2) → ℂ

/-- The Pauli string `X^x Z^z = ⨂_q X_q^{x_q} Z_q^{z_q}` (`X^x`, `Z^z` are the published
`GoodQLTC.pauliX`, `GoodQLTC.pauliZ`). On one qubit `X^1Z^0 = X`, `X^0Z^1 = Z`, `X^1Z^1 = XZ = -iY`. -/
noncomputable def pauliXZ {n : ℕ} (x z : Fin n → ZMod 2) : Op n :=
  GoodQLTC.pauliX x * GoodQLTC.pauliZ z

/-- Eq. (1): `A ∈ P_n = {±1, ±i} × {I, X, Y, Z}^{⊗n}`, written as `A = i^k X^x Z^z`
(since `Y = i X Z`, the two descriptions give the same set). -/
def IsPauli {n : ℕ} (A : Op n) : Prop :=
  ∃ (k : ℕ) (x z : Fin n → ZMod 2), A = (Complex.I ^ k) • pauliXZ x z

/-- `A` is a Pauli operator up to a phase: `A = c X^x Z^z` with `|c| = 1`. -/
def IsPauliUpToPhase {n : ℕ} (A : Op n) : Prop :=
  ∃ (c : ℂ) (x z : Fin n → ZMod 2), ‖c‖ = 1 ∧ A = c • pauliXZ x z

/-- `A ∈ P_n` has weight at most `w`: `A = i^k X^x Z^z` with `|supp x ∪ supp z| ≤ w`. -/
def IsPauliWeightLE {n : ℕ} (A : Op n) (w : ℕ) : Prop :=
  ∃ (k : ℕ) (x z : Fin n → ZMod 2),
    A = (Complex.I ^ k) • pauliXZ x z ∧ GoodQLTC.pauliWeight x z ≤ w

/-- The single-qubit Pauli `X_q^a Z_q^b` acting on qubit `q` (identity elsewhere). -/
noncomputable def singlePauli {n : ℕ} (q : Fin n) (a b : ZMod 2) : Op n :=
  pauliXZ (Pi.single q a) (Pi.single q b)

/-- Eq. (2), second level of the Clifford hierarchy: `U ∈ C(2)` iff `U P U† ∈ P_n` for every
`P ∈ P_n`. (Taking `P = I` forces `U U† = I`, so every such `U` is unitary.) -/
def IsClifford {n : ℕ} (U : Op n) : Prop :=
  ∀ P : Op n, IsPauli P → IsPauli (U * P * Uᴴ)

/-- `A` acts only on the qubits in `S` (it is `A_S ⊗ I`): `A` commutes with every single-qubit
Pauli on every qubit outside `S`. -/
def SupportedOn {n : ℕ} (A : Op n) (S : Finset (Fin n)) : Prop :=
  ∀ q ∉ S, ∀ a b : ZMod 2, Commute A (singlePauli q a b)

/-- Eq. (19): the multiplicative group commutator `[A, B] := A B A† B†`. -/
def gcomm {n : ℕ} (A B : Op n) : Op n := A * B * Aᴴ * Bᴴ

/-- Eq. (20): `A` and `B` effectively commute on `ψ`: `[A, B] ψ = ψ`. -/
def EffComm {n : ℕ} (A B : Op n) (ψ : Vec n) : Prop := gcomm A B *ᵥ ψ = ψ

/-- Eq. (22): `A` and `B` effectively anticommute on `ψ`: `[A, B] ψ = -ψ`. -/
def EffAnti {n : ℕ} (A B : Op n) (ψ : Vec n) : Prop := gcomm A B *ᵥ ψ = -ψ

/-- The group generated by the (unitary) current generators `G_1, …, G_n`: all finite products of
the `G_j` and their adjoints `G_j† = G_j^{-1}`. -/
def curGroup {n : ℕ} (G : Fin n → Op n) : Submonoid (Op n) :=
  Submonoid.closure (Set.range G ∪ Set.range (fun j => (G j)ᴴ))

/-- The common `+1` eigenspace (stabilizer subspace) of `G_1, …, G_n`. -/
noncomputable def stabSpace {n : ℕ} (G : Fin n → Op n) : Submodule ℂ (Vec n) :=
  ⨅ j, LinearMap.ker (Matrix.toLin' (G j - 1))

/-- `G_1, …, G_n` uniquely stabilize `ψ`: `ψ ≠ 0` is a common `+1` eigenvector and every
common `+1` eigenvector is a multiple of `ψ` (the stabilizer subspace is the line `ℂψ`). -/
def UniquelyStabilizes {n : ℕ} (G : Fin n → Op n) (ψ : Vec n) : Prop :=
  ψ ≠ 0 ∧ (∀ j, G j *ᵥ ψ = ψ) ∧ ∀ φ : Vec n, (∀ j, G j *ᵥ φ = φ) → ∃ c : ℂ, φ = c • ψ

/-- Squared Euclidean norm `‖v‖² = ∑_b |v_b|²`. -/
noncomputable def sqNorm {n : ℕ} (v : Vec n) : ℝ := ∑ b, ‖v b‖ ^ 2

/-- `ψ` is a normalized state. -/
def IsUnitVec {n : ℕ} (ψ : Vec n) : Prop := sqNorm ψ = 1

/-- The outcome sign `(-1)^b` of a `±1`-valued measurement, `b = false ↦ +1`, `b = true ↦ -1`. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

/-- Eq. (146): the projector `Π_m(M) = (I + m M)/2` for the outcome `m = (-1)^b`. -/
noncomputable def proj {n : ℕ} (b : Bool) (M : Op n) : Op n :=
  (1 / 2 : ℂ) • (1 + sgn b • M)

/-- Born probability `‖Π_m(M) ψ‖²` of outcome `m = (-1)^b` when measuring `M` on `ψ`. -/
noncomputable def bornProb {n : ℕ} (b : Bool) (M : Op n) (ψ : Vec n) : ℝ :=
  sqNorm (proj b M *ᵥ ψ)

/-- Post-measurement state `Π_m(M) ψ / ‖Π_m(M) ψ‖` for the outcome `m = (-1)^b`. -/
noncomputable def postState {n : ℕ} (b : Bool) (M : Op n) (ψ : Vec n) : Vec n :=
  ((Real.sqrt (bornProb b M ψ) : ℂ)⁻¹) • (proj b M *ᵥ ψ)

/-- The ordered product `∏_{j=1}^n G_j^{m_j}` for `m ∈ F₂^n`, taken in increasing `j`. -/
def orderedProd {n : ℕ} (G : Fin n → Op n) (m : Fin n → ZMod 2) : Op n :=
  ((List.finRange n).map (fun j => if m j = 1 then G j else 1)).prod

/-- `(-1)^x` for `x ∈ F₂`. -/
def zsign (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

end CliffStabSim.Update


