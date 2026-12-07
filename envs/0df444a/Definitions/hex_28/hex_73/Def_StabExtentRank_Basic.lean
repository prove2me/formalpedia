-- Prove2me | Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
-- name    : StabExtentRank_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:35.165489+00:00
-- url     : https://prove2.me/theorems/28737c89-eac6-5b53-b402-fb7de04bb41f
-- title:
--   Inner products and norms on $(\mathbb C^2)^{\otimes n}$, phase-free Paulis $W_p$, stabilizer codes and stabilizer groups $H_s$, $G_s$
-- statement:
--   Throughout, $\mathcal H_n=(\mathbb C^2)^{\otimes n}$ with $N=2^n$, and vectors are written in the computational basis as functions $v:\{0,1\}^n\to\mathbb C$. The inner product $\langle v,w\rangle=\sum_x\overline{v(x)}\,w(x)$ is conjugate-linear in the first argument, $\|v\|^2=\sum_x|v(x)|^2$, the Frobenius norm of an operator is $\|A\|_F^2=\operatorname{Tr}(A^\dagger A)=\sum_{x,y}|A_{xy}|^2$, and $\|A\|_{\mathrm{op}}=\sup_{\|v\|\le1}\|Av\|$. An orthogonal projector $P$ onto a subspace $V$ is a Hermitian idempotent whose fixed vectors are exactly $V$.
--
--   **Phase-free Pauli group** (Definition 2.1). The Pauli group $\mathcal P_n=\{i^cW:c\in\mathbb Z_4\}$ includes the phases $\{\pm1,\pm i\}$; its phase-free quotient $\bar{\mathcal P}_n=\mathcal P_n/\{\pm I,\pm iI\}$ is identified with $\mathbb F_2^{2n}$, the class $p=(x,z)$ being the class of $X^xZ^z$. Each class has the Hermitian representative
--   $$W_p=\bigotimes_{i=1}^n i^{x_iz_i}X^{x_i}Z^{z_i}\in\{I,X,Y,Z\}^{\otimes n}.$$
--   Two classes commute when their representatives commute; a commuting subgroup has pairwise commuting representatives, and a maximal commuting subgroup is one contained in no larger commuting subgroup. $Z_n=\{Z^x:x\in\mathbb F_2^n\}$ is the subgroup of diagonal classes, and $Z_j$ denotes a $Z$ on qubit $j$. A Clifford unitary $U$ maps the class $p$ to the class $q$ when $UW_pU^\dagger=i^cW_q$ for some $c$.
--
--   **Stabilizer codes** (Definition 2.5). A signed Hermitian Pauli is $\pm W_p$. A stabilizer code $C\subseteq\mathcal H_n$ is the common $+1$ eigenspace of an abelian group $H_C$ of signed Hermitian Paulis not containing $-I$; its dimension is $\dim C$. For a decomposition $v=\sum_{i=1}^tc_is_i$, "$C$ contains at least $r$ of the displayed stabilizer states" means that $s_i\in C$ for at least $r$ indices $i$. For a signed Hermitian Pauli $g$ the Pauli projector is $Q=(I-g)/2$.
--
--   **Stabilizer groups of a state** (Definition 2.6). For a state $s$, $H_s=\{P\in\mathcal P_n:Ps=s\}$ is its signed stabilizer group and $G_s=\{\bar P:P\in H_s\}\subseteq\bar{\mathcal P}_n$ its phase-free stabilizer group.
--
--   Stabilizer states (the normalized representatives $\mathrm{Stab}_n$), Clifford unitaries and the stabilizer rank $\chi$ are the published `StabilizerRank` definitions.
--
--   **Formalization Note** Bits are `Bool` in the published state space and elements of `ZMod 2` in $\bar{\mathcal P}_n$; `bitVec` converts. `IsStabilizerState` admits every global phase of a stabilizer ray, which changes none of the quantities below (each is phase-invariant). The Pauli group `pauliGroup n` is the same set as the published `pauliGroupSet n`.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Section 2 conventions p. 7; Definitions 2.1, 2.5, 2.6, pp. 7-8

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank

/-!
Basic objects for Sinha and Lovitz, *Improved bounds on stabilizer extent and Clifford rank*
(arXiv:2610.06819v1), Section 2.1, pp. 7-8.

* the Hilbert-space inner product, Euclidean norm, Frobenius norm and operator norm on
  `H_n = (ℂ²)^{⊗n}` (written as functions on bit strings), and orthogonal projectors;
* the phase-free Pauli group `P̄_n ≅ 𝔽₂^{2n}` (Definition 2.1) with its Hermitian representatives
  `W_p ∈ {I,X,Y,Z}^{⊗n}`, commuting and maximal commuting subgroups, the diagonal classes `Z_n`;
* the Pauli group `P_n` with phases, Clifford conjugation of classes;
* stabilizer codes (Definition 2.5) and the signed / phase-free stabilizer groups `H_s`, `G_s`
  (Definition 2.6).

Vectors are `StabilizerRank.QState n = Bits n → ℂ` and stabilizer states, Clifford unitaries and
the stabilizer rank are the published `StabilizerRank` definitions.
-/

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Operators on `n` qubits: `2^n × 2^n` complex matrices indexed by bit strings. -/
abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

variable {n : ℕ}

/-! ### Inner product and norms on `H_n` -/

/-- The inner product `⟨v, w⟩ = ∑ₓ conj(v x) w x`, conjugate-linear in the first argument
(Section 2, p. 7). -/
def inner (v w : QState n) : ℂ := ∑ x, conj (v x) * w x

/-- The squared Euclidean norm `‖v‖² = ∑ₓ |v x|²`. -/
noncomputable def normSq (v : QState n) : ℝ := ∑ x, ‖v x‖ ^ 2

/-- The Euclidean norm `‖v‖`. -/
noncomputable def vnorm (v : QState n) : ℝ := Real.sqrt (normSq v)

/-- The squared Frobenius norm `‖A‖_F² = Tr(A†A) = ∑_{x,y} |A x y|²` (p. 3). -/
noncomputable def frobSq (A : Op n) : ℝ := ∑ x, ∑ y, ‖A x y‖ ^ 2

/-- The operator norm `‖A‖_op = sup_{‖v‖ ≤ 1} ‖A v‖` for the Euclidean norm. -/
noncomputable def opNorm (A : Op n) : ℝ :=
  sSup ((fun v => vnorm (A *ᵥ v)) '' {v : QState n | vnorm v ≤ 1})

/-- `P` is the orthogonal projector onto the subspace `V`: `P² = P`, `P† = P`, and the vectors fixed
by `P` are exactly the vectors of `V`. -/
def IsOrthProj (P : Op n) (V : Submodule ℂ (QState n)) : Prop :=
  P * P = P ∧ Pᴴ = P ∧ ∀ v, v ∈ V ↔ P *ᵥ v = v

/-! ### The phase-free Pauli group (Definition 2.1) -/

/-- The phase-free Pauli group `P̄_n = P_n / {±I, ±iI} ≅ 𝔽₂^{2n}`: the class `p = (x, z)` is the
class of `X^x Z^z`. Its group law (addition) is multiplication of classes; the identity class
`e = I^{⊗n}` is `0`. -/
abbrev PBar (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- A bit as an element of `𝔽₂`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- A bit string as a vector of `𝔽₂^n`. -/
def bitVec (x : Bits n) : Fin n → ZMod 2 := fun i => bit (x i)

/-- The single-qubit Hermitian Pauli of class `(a, b)`: `i^{ab} X^a Z^b`, i.e. `(0,0) ↦ I`,
`(1,0) ↦ X`, `(0,1) ↦ Z`, `(1,1) ↦ Y`. Entry `(y, x)` is `i^{ab} (-1)^{b x} [y = x ⊕ a]`. -/
noncomputable def sigma1 (a b : ZMod 2) (y x : Bool) : ℂ :=
  if bit y = bit x + a then Complex.I ^ (a.val * b.val) * (-1 : ℂ) ^ (b.val * (bit x).val) else 0

/-- The canonical representative `W_p ∈ {I, X, Y, Z}^{⊗n}` of the class `p` (Definition 2.1): the
tensor product of the single-qubit Hermitian Paulis `sigma1 (p.1 i) (p.2 i)`. -/
noncomputable def pauliW (p : PBar n) : Op n :=
  Matrix.of fun y x => ∏ i, sigma1 (p.1 i) (p.2 i) (y i) (x i)

/-- Two classes commute when their representatives commute (p. 7). -/
def PauliCommute (p q : PBar n) : Prop := pauliW p * pauliW q = pauliW q * pauliW p

/-- A commuting subgroup of `P̄_n`: its representatives commute with each other (p. 7). -/
def IsCommutingSubgroup (G : AddSubgroup (PBar n)) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, PauliCommute p q

/-- A maximal commuting subgroup of `P̄_n`: a commuting subgroup contained in no strictly larger
commuting subgroup. -/
def IsMaxCommuting (G : AddSubgroup (PBar n)) : Prop :=
  IsCommutingSubgroup G ∧ ∀ G' : AddSubgroup (PBar n), IsCommutingSubgroup G' → G ≤ G' → G' = G

/-- The diagonal classes `Z_n = {Z^x : x ∈ 𝔽₂^n} = ⟨Z_1, …, Z_n⟩` (Lemma 2.7). -/
def zClasses (n : ℕ) : Set (PBar n) := {p | p.1 = 0}

/-- The class of the single-qubit operator `Z_j` (a `Z` on qubit `j`, identity elsewhere). -/
def zSingle (j : Fin n) : PBar n := (0, Pi.single j 1)

/-! ### The Pauli group with phases and Clifford conjugation -/

/-- The `n`-qubit Pauli group `P_n = {i^c W_p : c ∈ ℤ₄, p ∈ P̄_n}`, phases included (Definition
2.1). It is the same set as `StabilizerRank.pauliGroupSet n = {i^c X^a Z^b}`. -/
def pauliGroup (n : ℕ) : Set (Op n) :=
  {P | ∃ (c : Fin 4) (p : PBar n), P = Complex.I ^ c.val • pauliW p}

/-- The Pauli operator `P` lies in the class `p`: `P = i^c W_p` for some phase `i^c`. -/
def InClass (P : Op n) (p : PBar n) : Prop := ∃ c : Fin 4, P = Complex.I ^ c.val • pauliW p

/-- Clifford conjugation of classes: `U W_p U† ∝ W_q`, i.e. `U` maps the class `p` to the class
`q`. -/
def ConjClass (U : Op n) (p q : PBar n) : Prop :=
  ∃ c : Fin 4, U * pauliW p * Uᴴ = Complex.I ^ c.val • pauliW q

/-- A signed Hermitian Pauli: `±W_p`. -/
def IsSignedPauli (g : Op n) : Prop := ∃ p : PBar n, g = pauliW p ∨ g = -pauliW p

/-- The Pauli projector `Q = (I - g)/2` of a signed Hermitian Pauli `g` (Lemma 2.9). -/
noncomputable def pauliProj (g : Op n) : Op n := (1 / 2 : ℂ) • (1 - g)

/-! ### Stabilizer codes (Definition 2.5) -/

/-- An abelian group of signed Hermitian Paulis not containing `-I` (Definition 2.5): it contains
`I`, is closed under products (inverses are automatic since `g² = I`), consists of signed Hermitian
Paulis, is abelian, and does not contain `-I`. -/
def IsSignedPauliGroup (H : Set (Op n)) : Prop :=
  1 ∈ H ∧ (∀ g ∈ H, ∀ h ∈ H, g * h ∈ H) ∧ (∀ g ∈ H, IsSignedPauli g) ∧
    (∀ g ∈ H, ∀ h ∈ H, g * h = h * g) ∧ (-1 : Op n) ∉ H

/-- The common `+1` eigenspace `{v : g v = v for all g ∈ H}`. -/
noncomputable def fixedSpace (H : Set (Op n)) : Submodule ℂ (QState n) :=
  ⨅ g ∈ H, LinearMap.ker (Matrix.mulVecLin g - LinearMap.id)

/-- A stabilizer code (Definition 2.5): the common `+1` eigenspace of an abelian group of signed
Hermitian Paulis not containing `-I`. Its dimension is `Module.finrank ℂ C`. -/
def IsStabilizerCode (C : Submodule ℂ (QState n)) : Prop :=
  ∃ H : Set (Op n), IsSignedPauliGroup H ∧ C = fixedSpace H

open Classical in
/-- The number of indices `i` of a displayed decomposition `∑ᵢ cᵢ sᵢ` whose stabilizer state `sᵢ`
lies in the code `C` ("the code contains at least `r` of the displayed stabilizer states"). -/
noncomputable def countIn {t : ℕ} (s : Fin t → QState n) (C : Submodule ℂ (QState n)) : ℕ :=
  (Finset.univ.filter fun i => s i ∈ C).card

/-! ### Stabilizer groups of a state (Definition 2.6) -/

/-- The signed stabilizer group `H_s = {P ∈ P_n : P s = s}` (Definition 2.6 (i)). -/
def signedStabGroup (s : QState n) : Set (Op n) := {P | P ∈ pauliGroup n ∧ P *ᵥ s = s}

/-- The phase-free stabilizer group `G_s = {P̄ : P ∈ H_s} ⊆ P̄_n` (Definition 2.6 (ii)). -/
def pfStabGroup (s : QState n) : Set (PBar n) :=
  {p | ∃ P ∈ signedStabGroup s, InClass P p}

end StabExtentRank


