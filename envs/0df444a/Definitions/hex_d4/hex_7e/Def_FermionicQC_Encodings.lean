-- Prove2me | Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings
-- name    : FermionicQC_Encodings
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:57:40.086614+00:00
-- url     : https://prove2.me/theorems/d47e6e21-2486-519f-929c-4b1f90606833
-- title:
--   Extraction {⇐j}, the Bravyi–Kitaev order ⪯, K(j), L(j), encoding (19), circuit (22), pair encoding (23)
-- statement:
--   Indices are binary strings with leading zeros.
--
--   - `bkLE s j`: $s\preceq j$ iff for some $l_0$, $s$ and $j$ agree on all bits $l\ge l_0$ and bits $l_0-1,\dots,0$ of $j$ are $1$ (p. 10).
--   - `bkK j` $=K(j)$: $j-2^{l_0}$ for every $l_0$ with bits $l_0,\dots,0$ of $j$ equal to $1$ (Eq. (20)); `bkL j` $=L(j)$: for every $l_0$ with bit $l_0$ of $j$ equal to $1$, the number with the bits of $j$ above $l_0$, a $0$ at $l_0$ and $1$s below (Eq. (21)).
--   - `bkCode m n` $=x$, $x_j=\sum_{s<m,\ s\preceq j}n_s\bmod2$, and `bkEncode m` $=J:|n\rangle\mapsto|x\rangle$ (Eq. (19)).
--   - `extract m j` $=\{\Leftarrow j\}:|n\rangle\mapsto(-1)^{n_j\sum_{s<j}n_s}|n_j\rangle\otimes|n_0,\dots,0,\dots,n_{m-1}\rangle$ (Eq. (17)), the extracted qubit in front (position $-1$).
--   - `zeroFront v` $=|0\rangle\otimes v$; `zerosFront p v` $=|0^p\rangle\otimes v$.
--   - `bkExtractCircuit m j`: the factors of $U'=\prod_{s\in L(j)}\Lambda(\sigma^z)[-1,s]\prod_{k\succeq j}\Lambda(\sigma^x)[-1,k]\prod_{s\in K(j)\cup\{j\}}\Lambda(\sigma^x)[s,-1]$ (Eq. (22)), leftmost first, position $-1$ being qubit $0$ and code qubit $s$ qubit $s+1$.
--   - `pairEncode m` $=E:|n_0\rangle\otimes\dots\otimes|n_{m-1}\rangle\mapsto|n_0,n_0,\dots,n_{m-1},n_{m-1}\rangle$ (Eq. (23)); `pairPositions j` the LFMs $2j_0,2j_0+1,2j_1,2j_1+1,\dots$; `pairLift X` $=X'=EXE^\dagger+(I-EE^\dagger)$.
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 5, Eqs. (16)-(23) (pp. 8-11)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
# Extraction `{⇐j}`, the Bravyi–Kitaev encoding (19)-(22) and the pair encoding (23)

Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 5 (pp. 8-11).

Indices `0, …, m-1` are read as binary strings with leading zeros (`3 = 11 = 011`).
* `bkLE s j` : `s ⪯ j` (p. 10): `s` and `j` agree on the bits `l ≥ l_0` and the bits `l_0 - 1, …, 0` of `j` are `1`.
* `bkK j`, `bkL j` : the sets `K(j)` of Eq. (20) and `L(j)` of Eq. (21).
* `bkCode m n = x`, `x_j = ∑_{s < m, s ⪯ j} n_s mod 2`, and `bkEncode m = J : |n⟩ ↦ |x⟩` (Eq. (19)).
* `extract m j = {⇐j} : H → B ⊗ H`, `|n⟩ ↦ (-1)^{n_j ∑_{s<j} n_s} |n_j⟩ ⊗ |n with n_j := 0⟩` (Eq. (17));
  the extracted qubit is the new leftmost qubit (position `-1`).
* `bkExtractCircuit m j` : the factors of `U′` in Eq. (22) on `m + 1` qubits (qubit `0` is position `-1`, code
  qubit `s` is qubit `s + 1`), leftmost factor first.
* `pairEncode m = E : |n_0⟩ ⊗ ⋯ ⊗ |n_{m-1}⟩ ↦ |n_0, n_0, …, n_{m-1}, n_{m-1}⟩` (Eq. (23)).
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- The partial order `s ⪯ j` of p. 10: `α_{t-1} ⋯ α_0 ⪯ β_{t-1} ⋯ β_0` iff for some `l_0`, `α_l = β_l` for
`l ≥ l_0` and `β_{l_0 - 1} = ⋯ = β_0 = 1`. (`2 ^ l_0 - 1 ≥ 0`: no truncation.) -/
def bkLE (s j : ℕ) : Prop :=
  ∃ l₀ : ℕ, s / 2 ^ l₀ = j / 2 ^ l₀ ∧ j % 2 ^ l₀ = 2 ^ l₀ - 1

/-- The set `K(j)` of Eq. (20): `α ∈ K(β)` iff for some `l_0`, `β_{l_0} = ⋯ = β_0 = 1`, `α_{l_0} = 0` and
`α_l = β_l` for `l ≠ l_0`, i.e. `α = β - 2^{l_0}`. -/
def bkK (j : ℕ) : Set ℕ :=
  {s | ∃ l₀ : ℕ, j % 2 ^ (l₀ + 1) = 2 ^ (l₀ + 1) - 1 ∧ s = j - 2 ^ l₀}

/-- The set `L(j)` of Eq. (21): `α ∈ L(β)` iff for some `l_0`, `β_{l_0} = 1`, `α_l = β_l` for `l > l_0`,
`α_{l_0} = 0` and `α_{l_0 - 1} = ⋯ = α_0 = 1`. -/
def bkL (j : ℕ) : Set ℕ :=
  {s | ∃ l₀ : ℕ, j.testBit l₀ = true ∧ s = j / 2 ^ (l₀ + 1) * 2 ^ (l₀ + 1) + (2 ^ l₀ - 1)}

/-- The code word of Eq. (19): `x_j = ∑_{s < m, s ⪯ j} n_s (mod 2)`. -/
def bkCode (m : ℕ) (n : Qubits m) : Qubits m := fun j =>
  ∑ s ∈ Finset.univ.filter (fun s : Fin m => bkLE s.val j.val), n s

/-- The Bravyi–Kitaev encoding `J : H → B^{⊗m}`, `J |n⟩ = |x⟩` with `x = bkCode m n` (Eq. (19)). -/
def bkEncode (m : ℕ) : Op m := fun x y => if x = bkCode m y then 1 else 0

/-- The LFM extraction operator `{⇐j} : H → B ⊗ H` of Eq. (17):
`{⇐j} |n_0, …, n_j, …, n_{m-1}⟩ = (-1)^{n_j ∑_{s=0}^{j-1} n_s} |n_j⟩ ⊗ |n_0, …, 0, …, n_{m-1}⟩`. -/
def extract (m : ℕ) (j : Fin m) : Matrix (Qubits (m + 1)) (Qubits m) ℂ := fun x y =>
  if x = Fin.cons (y j) (Function.update y j 0) then
    (-1 : ℂ) ^ ((y j).val * ∑ s ∈ Finset.univ.filter (fun s : Fin m => s < j), (y s).val)
  else 0

/-- `|0⟩ ⊗ |v⟩`: a new leftmost qubit in the state `|0⟩`. -/
def zeroFront {m : ℕ} (v : Qubits m → ℂ) : Qubits (m + 1) → ℂ := fun x =>
  if x 0 = 0 then v (Fin.tail x) else 0

/-- `|0…0⟩ ⊗ |v⟩` with `p` ancilla qubits in front (positions `0, …, p - 1`) and the `m` code qubits behind. -/
def zerosFront {m : ℕ} (p : ℕ) (v : Qubits m → ℂ) : Qubits (p + m) → ℂ := fun x =>
  if ∀ i : Fin p, x (Fin.castAdd m i) = 0 then v (fun i => x (Fin.natAdd p i)) else 0

/-- The factors of the operator `U′` of Eq. (22), leftmost first:
`∏_{s ∈ L(j)} Λ(σ^z)[-1, s] · ∏_{k ⪰ j, k < m} Λ(σ^x)[-1, k] · ∏_{s ∈ K(j) ∪ {j}} Λ(σ^x)[s, -1]`
(the rightmost group acts first; the factors inside a group commute and are listed in increasing order).
Position `-1` is qubit `0`, code qubit `s` is qubit `s + 1`. -/
def bkExtractCircuit (m : ℕ) (j : Fin m) : List (Op (m + 1)) :=
  ((List.finRange m).filter (fun s => decide (s.val ∈ bkL j.val))).map (fun s => gate2 cz 0 s.succ) ++
  ((List.finRange m).filter (fun k => decide (bkLE j.val k.val))).map (fun k => gate2 cnot 0 k.succ) ++
  ((List.finRange m).filter (fun s => decide (s.val ∈ bkK j.val ∨ s = j))).map
    (fun s => gate2 cnot s.succ 0)

/-- Position of the second LFM of the pair representing qubit `j` (`b = 0, 1`): `2j + b` (Eq. (23)). -/
def pairIdx {m : ℕ} (j : Fin m) (b : Fin 2) : Fin (2 * m) :=
  ⟨2 * j.val + b.val, by have := j.isLt; have := b.isLt; omega⟩

/-- The pair encoding `E` of Eq. (23): `|n_0⟩ ⊗ ⋯ ⊗ |n_{m-1}⟩ ↦ |n_0, n_0, n_1, n_1, …, n_{m-1}, n_{m-1}⟩`. -/
def pairEncode (m : ℕ) : Matrix (Qubits (2 * m)) (Qubits m) ℂ := fun x y =>
  if ∀ j : Fin m, ∀ b : Fin 2, x (pairIdx j b) = y j then 1 else 0

/-- The LFM positions `2j_0, 2j_0 + 1, 2j_1, 2j_1 + 1, …` of the pairs representing the qubits `j_0, j_1, …`. -/
def pairPositions {m p : ℕ} (j : Fin p → Fin m) : Fin (2 * p) → Fin (2 * m) := fun r =>
  pairIdx (j ⟨r.val / 2, by have := r.isLt; omega⟩) ⟨r.val % 2, by omega⟩

/-- The `2p`-LFM representative `X′ = E X E† + (I - E E†)` of a `p`-qubit operator `X` (Eq. (23): it acts as
`X` on the code subspace and as the identity on its orthogonal complement). -/
def pairLift {p : ℕ} (X : Op p) : Op (2 * p) :=
  pairEncode p * X * (pairEncode p)ᴴ + (1 - pairEncode p * (pairEncode p)ᴴ)

end FermionicQC


