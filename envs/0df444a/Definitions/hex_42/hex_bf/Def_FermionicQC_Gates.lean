-- Prove2me | Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
-- name    : FermionicQC_Gates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:48.699879+00:00
-- url     : https://prove2.me/theorems/42bff84e-0671-5eb4-bb35-d0160afc54fe
-- title:
--   Gate applications X[…], X{…}, X{{…}}, Λ(U), CNOT, CZ, circuits and universality
-- statement:
--   - `pauliOn σ`: the tensor product $\bigotimes_{e\in E}\sigma_e$ on qubits indexed by a finite type $E$.
--   - `qubitApply X j` $=X[j_0,\dots,j_{p-1}]=P^{-1}(X\otimes I)P$ (p. 5).
--   - `carSubst b X`: the substitution $a_r\mapsto b_r$ in $X=\sum_{u,v}X_{uv}|u\rangle\langle v|$, using $|u\rangle\langle v|=(a_0^\dagger)^{u_0}\cdots(a_{p-1}^\dagger)^{u_{p-1}}\prod_ra_ra_r^\dagger\big((a_0^\dagger)^{v_0}\cdots\big)^\dagger$; when the $b_r$ satisfy the CAR this is the algebra homomorphism $a_r\mapsto b_r$.
--   - `lfmApply X j` $=X\{j_0,\dots,j_{p-1}\}$: substitute $a_{j_r}$ for $a_r$ (p. 5).
--   - `cAt n i` $=c_i$ of Eq. (24) (the published Jordan–Wigner `majorana`).
--   - `majoranaApply X j` $=X\{\{j_0,\dots,j_{2q-1}\}\}$: substitute $c_{j_r}$ for $c_r$ (p. 12), i.e. $a_r\mapsto(c_{j_{2r}}+ic_{j_{2r+1}})/2$.
--   - `op1`, `ctrl U` $=\Lambda(U)$ (control first), `phaseCtrl c` $=\Lambda(c)=\mathrm{diag}(1,c)$, `cnot` $=\Lambda(\sigma^x)$, `cz` $=D=\Lambda(\sigma^z)$, `qswap` $=(\leftrightarrow)$, `gate2 U a b` $=U[a,b]$, `IsCnotCz g`.
--   - `Gate` $=\Sigma_p\,\mathrm{Op}\,p$; `qubitApps`, `lfmApps`, `majApps`: applications of gates of a set to distinct qubits / LFMs / Majorana sites; a circuit is an element of the generated monoid.
--   - `padAnc a ξ` $=\xi\otimes|0^a\rangle$ (ancillas padded on the right, p. 4).
--   - `IsUniversalParity apps`: for every $m$, every parity-preserving unitary $U$ on $m$ modes and every $\varepsilon>0$, some circuit $C$ on $m+a$ modes and phase $\theta$ satisfy $\|C(\xi\otimes|0^a\rangle)-e^{i\theta}(U\xi)\otimes|0^a\rangle\|\le\varepsilon\|\xi\|$ for all $\xi$ (p. 4: universality "to any given precision, using ancillas"; p. 5: gates up to overall phase factors).
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 3 (p. 5), Sec. 4 (pp. 4-8), Sec. 6 (p. 12)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock

/-!
# Gate applications `X[…]`, `X{…}`, `X{{…}}`, controlled gates, circuits and universality

Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 1-3 (pp. 3-5), Sec. 4 (p. 6),
Sec. 6 (p. 12).

* `qubitApply X j = X[j_0, …, j_{p-1}] = P⁻¹ (X ⊗ I) P` (p. 5), for qubits indexed by any finite type `E`
  (used with `E = Fin m` and, in Sec. 8, with the edges of a graph).
* `lfmApply X j = X{j_0, …, j_{p-1}}` (p. 5): expand `X` in `a_0, …, a_{p-1}, a_0†, …` and substitute `a_{j_r}`
  for `a_r`. It is defined as the image of `X` under the unital algebra homomorphism determined by
  `a_r ↦ a_{j_r}`, written out on the matrix units
  `|u⟩⟨v| = (a_0†)^{u_0} ⋯ (a_{p-1}†)^{u_{p-1}} · ∏_r a_r a_r† · ((a_0†)^{v_0} ⋯ (a_{p-1}†)^{v_{p-1}})†`.
* `majoranaApply X j = X{{j_0, …, j_{2q-1}}}` (p. 12): substitute `c_{j_r}` for `c_r` (Eq. (24),
  `a_r = (c_{2r} + i c_{2r+1})/2`).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- Operators on the qubits indexed by a finite type `E` (Hilbert space `(ℂ²)^{⊗E}`). -/
abbrev EOp (E : Type) := Matrix (E → Fin 2) (E → Fin 2) ℂ

/-- The Pauli string `⊗_{e ∈ E} σ_e` on qubits indexed by `E` (generalizes `FermiCap.Gaussian.pauliString`,
which is the case `E = Fin n`). -/
def pauliOn {E : Type} [Fintype E] (σ : E → Matrix (Fin 2) (Fin 2) ℂ) : EOp E :=
  fun x y => ∏ e, σ e (x e) (y e)

/-- Qubit gate application (p. 5): `X[j_0, …, j_{p-1}] = P⁻¹ (X ⊗ I) P` for an operator `X` on `p` qubits and
distinct qubits `j_0, …, j_{p-1}` (the statements always assume `j` injective). -/
def qubitApply {E : Type} {p : ℕ} (X : Op p) (j : Fin p → E) : EOp E :=
  fun x y => if ∀ e, e ∉ Set.range j → x e = y e then X (x ∘ j) (y ∘ j) else 0

/-- `(b_0†)^{u_0} (b_1†)^{u_1} ⋯ (b_{p-1}†)^{u_{p-1}}` for a family `b` of operators. -/
def creMono {M : Type} [Fintype M] [DecidableEq M] {p : ℕ} (b : Fin p → Matrix M M ℂ) (u : Qubits p) :
    Matrix M M ℂ :=
  (List.ofFn (fun r : Fin p => if u r = 1 then (b r)ᴴ else 1)).prod

/-- `∏_r b_r b_r†` (for `b = a`, the projector `|0…0⟩⟨0…0|`). -/
def vacProj {M : Type} [Fintype M] [DecidableEq M] {p : ℕ} (b : Fin p → Matrix M M ℂ) : Matrix M M ℂ :=
  (List.ofFn (fun r : Fin p => b r * (b r)ᴴ)).prod

/-- The substitution `a_r ↦ b_r` applied to an operator `X` on `p` LFMs: `X = ∑_{u,v} X_{uv} |u⟩⟨v|` with
`|u⟩⟨v| = creMono a u · vacProj a · (creMono a v)†`, and every `a_r` replaced by `b_r`. When the `b_r` satisfy
the CAR (2) this is the unital algebra homomorphism `a_r ↦ b_r`. -/
def carSubst {M : Type} [Fintype M] [DecidableEq M] {p : ℕ} (b : Fin p → Matrix M M ℂ) (X : Op p) :
    Matrix M M ℂ :=
  ∑ u : Qubits p, ∑ v : Qubits p, X u v • (creMono b u * vacProj b * (creMono b v)ᴴ)

/-- LFM gate application `X{j_0, …, j_{p-1}}` (p. 5): substitute `a_{j_r}` for `a_r` in the expansion of `X`.
The statements always assume `j` injective (distinct LFMs). -/
def lfmApply {m p : ℕ} (X : Op p) (j : Fin p → Fin m) : Op m :=
  carSubst (fun r => annihilate m (j r)) X

/-- The Majorana operator `c_i` on `n` LFMs (Eq. (24)), indexed by a natural number; it is the published
Jordan–Wigner `FermiCap.Gaussian.majorana n ⟨i, _⟩` for `i < 2n` (and `0` otherwise, never used). -/
def cAt (n i : ℕ) : Op n :=
  if h : i < 2 * n then majorana n ⟨i, h⟩ else 0

/-- Majorana gate application `X{{j_0, …, j_{2q-1}}}` (p. 12) of an operator `X` on `2q` Majorana fermions
(= `q` LFMs): substitute `c_{j_r}` for `c_r`, i.e. `a_r = (c_{2r} + i c_{2r+1})/2 ↦ (c_{j_{2r}} + i c_{j_{2r+1}})/2`.
The statements always assume `j` injective. -/
def majoranaApply {n q : ℕ} (X : Op q) (j : Fin (2 * q) → Fin (2 * n)) : Op n :=
  carSubst (fun r : Fin q =>
    (1 / 2 : ℂ) • (cAt n (j ⟨2 * r.val, by omega⟩) + Complex.I • cAt n (j ⟨2 * r.val + 1, by omega⟩))) X

/-- A one-qubit matrix as an operator on `Qubits 1`. -/
def op1 (σ : Matrix (Fin 2) (Fin 2) ℂ) : Op 1 := fun x y => σ (x 0) (y 0)

/-- The controlled gate `Λ(U)` (p. 5): `Λ(U) |a⟩ ⊗ |ξ⟩ = |a⟩ ⊗ U^a |ξ⟩`, control qubit first. -/
def ctrl {p : ℕ} (U : Op p) : Op (p + 1) := fun x y =>
  if x 0 = y 0 then (if y 0 = 1 then U (Fin.tail x) (Fin.tail y) else (1 : Op p) (Fin.tail x) (Fin.tail y))
  else 0

/-- `Λ(e^{iφ})` for a phase `c` (the case `p = 0` of `Λ`): `diag(1, c)` on one qubit (p. 5). -/
def phaseCtrl (c : ℂ) : Op 1 := ctrl (p := 0) (c • (1 : Op 0))

/-- `Λ(σ^x)` (CNOT), control first. -/
def cnot : Op 2 := ctrl (op1 pauliX)

/-- `D = Λ(σ^z)` (CZ), the swap defect operator of Eq. (6): `|a, b⟩ ↦ (-1)^{ab} |a, b⟩`. -/
def cz : Op 2 := ctrl (op1 pauliZ)

/-- The qubit swap `(↔) : |n_0, n_1⟩ ↦ |n_1, n_0⟩` (p. 5). -/
def qswap : Op 2 := fun x y => if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

/-- A two-qubit gate `U[a, b]` applied to qubits `a, b` (with `a ≠ b` in every use). -/
def gate2 {E : Type} (U : Op 2) (a b : E) : EOp E := qubitApply U ![a, b]

/-- `g` is a gate application `CNOT[a, b]` or `CZ[a, b]` on two distinct qubits. -/
def IsCnotCz {E : Type} (g : EOp E) : Prop :=
  ∃ a b : E, a ≠ b ∧ (g = gate2 cnot a b ∨ g = gate2 cz a b)

/-- A gate (p. 5): an operator on a standard set of `p` qubits / LFMs (for Majorana gates: on `p` LFMs =
`2p` Majorana fermions). -/
abbrev Gate := Σ p : ℕ, Op p

/-- Qubit applications `U[j_0, …]` of gates of `A` to distinct qubits of `n` qubits. -/
def qubitApps (A : Set Gate) (n : ℕ) : Set (Op n) :=
  {M | ∃ g ∈ A, ∃ j : Fin g.1 → Fin n, Function.Injective j ∧ M = qubitApply g.2 j}

/-- LFM applications `U{j_0, …}` of gates of `A` to distinct LFMs of `n` LFMs. -/
def lfmApps (A : Set Gate) (n : ℕ) : Set (Op n) :=
  {M | ∃ g ∈ A, ∃ j : Fin g.1 → Fin n, Function.Injective j ∧ M = lfmApply g.2 j}

/-- Majorana applications `U{{j_0, …}}` of gates of `A` to distinct Majorana sites of `n` LFMs. -/
def majApps (A : Set Gate) (n : ℕ) : Set (Op n) :=
  {M | ∃ g ∈ A, ∃ j : Fin (2 * g.1) → Fin (2 * n), Function.Injective j ∧ M = majoranaApply g.2 j}

/-- `|ξ⟩ ⊗ |0…0⟩`: the input padded on the right by `a` ancillas in the state `|0⟩` (p. 4). -/
def padAnc {m : ℕ} (a : ℕ) (ξ : Qubits m → ℂ) : Qubits (m + a) → ℂ := fun x =>
  if ∀ i : Fin a, x (Fin.natAdd m i) = 0 then ξ (fun i => x (Fin.castAdd a i)) else 0

/-- Universality for parity-preserving operators (pp. 4-8): for the gate applications `apps n` available on
`n` qubits / LFMs, every parity-preserving unitary `U` on `m` modes is represented by a circuit (a finite product
of gate applications, `Submonoid.closure`) to any precision `ε`, using `a` ancillas in `|0⟩` padded on the right
that return to `|0⟩`, up to an overall phase `e^{iθ}`. -/
def IsUniversalParity (apps : ∀ n : ℕ, Set (Op n)) : Prop :=
  ∀ (m : ℕ) (U : Op m), U ∈ unitary (Op m) → IsParityPreserving U → ∀ ε : ℝ, 0 < ε →
    ∃ a : ℕ, ∃ C ∈ Submonoid.closure (apps (m + a)), ∃ θ : ℝ, ∀ ξ : Qubits m → ℂ,
      vnorm (C *ᵥ padAnc a ξ - Complex.exp (↑θ * Complex.I) • padAnc a (U *ᵥ ξ)) ≤ ε * vnorm ξ

end FermionicQC


