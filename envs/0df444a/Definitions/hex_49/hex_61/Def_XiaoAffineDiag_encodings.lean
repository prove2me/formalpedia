-- Prove2me | Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings
-- name    : XiaoAffineDiag_encodings
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:28.592884+00:00
-- url     : https://prove2.me/theorems/49614730-996e-54ed-a03e-17522d1570c7
-- title:
--   Input and output encodings for the word RAM; the $\mathcal{XD}^{(2)}$ normal form (S41)
-- statement:
--   Every object the algorithms read or write is a finite list of small integers:
--   - a bit string: its entries $0/1$;
--   - a Pauli string $i^kX(x)Z(z)$: $[k]\,x\,z$;
--   - gates: $X_i\mapsto[0,i]$, $\mathrm{CNOT}_{c\to t}\mapsto[1,c,t]$, $U_{q,a}\mapsto[2,q,|a|,a_1,\dots]$;
--   - a layer: its gate count followed by its gates, and a circuit: $T$ followed by its layers;
--   - a list of Pauli strings (a tableau, the checks): its length followed by the strings;
--   - a fault configuration: its $T+1$ Pauli strings;
--   - an element $\omega^p\big(\prod_iS_i^{s_i}\big)\big(\prod_{i<j}\mathrm{CZ}_{ij}^{\Gamma_{ij}}\big)X(x)$ of $\mathcal{XD}^{(2)}_n$ in the normal form (S41), with $\omega=e^{i\pi/4}$: $[p]$, then $s$, then $\Gamma$ row by row, then $x$.
--
--   An exact value is output as a list $[a_0,a_1,a_2,a_3,k]$ denoting $(a_0+a_1\zeta+a_2\zeta^2+a_3\zeta^3)\,2^k$ with $\zeta=e^{i\pi/4}$ and $k\in\mathbb Z$. This is the ring $\mathbb Z[\zeta_8][1/2]$, which contains every stabilizer-state overlap and every value the estimators output. A syndrome is output as $m$ integers read mod 2.
--
--   The polynomial bounds are stated in the instance size $n+m+|C|+T+1$ ($|C|$ the circuit size, $T$ its depth).
--
--   **Formalization Note** The normal form (S41) is the input syntax of observables. Theorem 7 and the noisy-output result prove that every element of $\mathcal{XD}^{(2)}_n$ is a global phase times such a form.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Section S4.3, Eq. (S41), SM p. 9 (PDF p. 16); Theorems 3, 6, 7

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
import Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM

/-!
# Input and output encodings for the word RAM; the `XD(2)` normal form (S41)

arXiv:2610.03605v1, Section S4.3, Eq. (S41), SM p. 9 (PDF p. 16); Theorems 3, 6, 7.

Every object the algorithms read or write is a finite list of small integers:

* a bit string `x ∈ ℤ₂^k`: its `k` entries `0/1`;
* a Pauli string `i^k X(x) Z(z)`: `[k] ++ x ++ z` (length `2n + 1`);
* a gate: `X i ↦ [0, i]`, `CNOT c t ↦ [1, c, t]`, `U_{q,a} ↦ [2, q, |a|, a₁, …]` (qubits of `a` in
  increasing order); a layer: `[#gates] ++ gates`; a circuit: `[T] ++ layers`;
* a list of `k` Pauli strings (a tableau, the checks): `[k] ++ strings`;
* a fault configuration: its `T + 1` Pauli strings;
* an element `ω^p (∏_i S_i^{s_i}) (∏_{i<j} CZ_{ij}^{Γ_ij}) X(x)` of `XD(2)_n` in the normal form (S41):
  `[p] ++ s ++ Γ (row by row, n² entries) ++ x`.

Outputs: a syndrome is a list of `m` integers read mod 2; an exact value is a list
`[a₀, a₁, a₂, a₃, k]` denoting `(a₀ + a₁ζ + a₂ζ² + a₃ζ³) · 2^k` with `ζ = e^{iπ/4}` and `k ∈ ℤ`
(the dyadic cyclotomic numbers `ℤ[ζ₈][1/2]`, which contain every stabilizer-state overlap and every
value the estimators output).
-/

open Matrix

namespace XiaoAffineDiag

/-- Encode a bit string. -/
def encBits {k : ℕ} (x : Fin k → ZMod 2) : List ℤ := List.ofFn fun i => ((x i).val : ℤ)

/-- Encode a Pauli string `i^k X(x) Z(z)` as `[k] ++ x ++ z`. -/
def encPauli {n : ℕ} (p : PauliString n) : List ℤ :=
  [(p.phase.val : ℤ)] ++ encBits p.x ++ encBits p.z

/-- Encode a gate. -/
def encGate {n : ℕ} : Gate n → List ℤ
  | .X i => [0, (i : ℤ)]
  | .CNOT c t => [1, (c : ℤ), (t : ℤ)]
  | .Diag q a => [2, (q : ℤ), (a.card : ℤ)] ++ (a.sort (· ≤ ·)).map fun j => ((j : ℕ) : ℤ)

/-- Encode a layer. -/
def encLayer {n : ℕ} (L : Layer n) : List ℤ := [(L.length : ℤ)] ++ (L.map encGate).flatten

/-- Encode a circuit. -/
def encCircuit {n : ℕ} (C : Circuit n) : List ℤ := [(C.length : ℤ)] ++ (C.map encLayer).flatten

/-- Encode a list of `k` Pauli strings. -/
def encPaulis {n k : ℕ} (S : Fin k → PauliString n) : List ℤ :=
  [(k : ℤ)] ++ (List.ofFn fun j => encPauli (S j)).flatten

/-- Encode a fault configuration. -/
def encFault {n T : ℕ} (e : FaultConfig n T) : List ℤ :=
  (List.ofFn fun j => encPauli (e j)).flatten

/-- Read a bit string of length `k` from a list (entries mod 2, missing entries `0`). -/
def decBits (k : ℕ) (l : List ℤ) : Fin k → ZMod 2 := fun i => ((l.getD i 0 : ℤ) : ZMod 2)

/-- `ζ = e^{iπ/4}`. -/
noncomputable def zeta8 : ℂ := Complex.exp (Real.pi * Complex.I / 4)

/-- Decode `[a₀, a₁, a₂, a₃, k]` as `(a₀ + a₁ζ + a₂ζ² + a₃ζ³) · 2^k`. -/
noncomputable def decValue (l : List ℤ) : ℂ :=
  ((l.getD 0 0 : ℂ) + (l.getD 1 0 : ℂ) * zeta8 + (l.getD 2 0 : ℂ) * zeta8 ^ 2 +
      (l.getD 3 0 : ℂ) * zeta8 ^ 3) * (2 : ℂ) ^ (l.getD 4 0)

/-- The normal form (S41) of an element of `XD(2)_n`:
`ω^p (∏_i S_i^{s_i}) (∏_{i<j} CZ_{ij}^{Γ_ij}) X(x)`, `ω = e^{iπ/4}`. Only `Γ i j` with `i < j` is
used. -/
structure XD2Form (n : ℕ) where
  p : ZMod 8
  s : Fin n → ZMod 4
  Γ : Fin n → Fin n → ZMod 2
  x : Bits n

/-- The matrix of an `XD(2)` normal form: the diagonal phase
`ω^p i^{Σ s_i y_i} (−1)^{Σ_{i<j} Γ_ij y_i y_j}` on `|y⟩`, after `X(x)`. -/
noncomputable def XD2Form.mat {n : ℕ} (o : XD2Form n) : Op n :=
  Matrix.diagonal (fun y : Bits n =>
      zeta8 ^ o.p.val * Complex.I ^ (∑ i, (o.s i).val * (y i).val) *
        (-1 : ℂ) ^ (∑ i, ∑ j, if i < j then (o.Γ i j).val * (y i).val * (y j).val else 0)) *
    xMat o.x

/-- Encode an `XD(2)` normal form. -/
def encXD2 {n : ℕ} (o : XD2Form n) : List ℤ :=
  [(o.p.val : ℤ)] ++ (List.ofFn fun i => ((o.s i).val : ℤ)) ++
    (List.ofFn fun i => encBits (o.Γ i)).flatten ++ encBits o.x

/-- Input of the syndrome algorithms of Theorem 3: `n`, the circuit, a tableau of `|Ω⟩`, the checks
and the fault configuration. -/
def synInput {n m : ℕ} (C : Circuit n) (S : Fin n → PauliString n) (M : Fin m → PauliString n)
    (e : FaultConfig n C.length) : List ℤ :=
  [(n : ℤ)] ++ encCircuit C ++ encPaulis S ++ encPaulis M ++ encFault e

/-- Encode light-cone intervals `[t₀(i), t₁(i))`, one pair per check. -/
def encIntervals {m : ℕ} (t₀ t₁ : Fin m → ℕ) : List ℤ :=
  (List.ofFn fun i => [((t₀ i : ℕ) : ℤ), ((t₁ i : ℕ) : ℤ)]).flatten

/-- The instance-size parameter `n + m + |C| + T + 1` in which the polynomial bounds are stated. -/
def instSize {n : ℕ} (m : ℕ) (C : Circuit n) : ℕ := n + m + C.size + C.length + 1

end XiaoAffineDiag


