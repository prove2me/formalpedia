-- Prove2me | Definitions.hex_48.hex_b7.Def_GongMSD_GaloisQudit
-- name    : GongMSD_GaloisQudit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:13:00.262308+00:00
-- url     : https://prove2.me/theorems/48b7e3dd-a3f9-5143-b6d8-318187a39dec
-- title:
--   Galois qudits over $\mathbb F_{2^s}$: qubit expansion, partial traces, $\mathrm{wt}(n)$, cyclotomic cosets and $\Gamma$, $U_7^\beta$, norm and qudit CCZ gates
-- statement:
--   $F=\mathbb F_{2^s}$ is `GaloisField 2 s`, $\mathrm{tr}=\mathrm{tr}_{F/\mathbb F_2}$. A Galois qudit is $s$ qubits through an $\mathbb F_2$-basis $B=(\alpha_1,\dots,\alpha_s)$: the bit string $b$ is $\gamma=\sum_ib_i\alpha_i$; a diagonal qudit gate $|\gamma\rangle\mapsto(-1)^{f(\gamma)}|\gamma\rangle$ becomes the $s$-qubit diagonal gate with entries $(-1)^{f(\sum_ib_i\alpha_i)}$, and $r$ qudits become $r\cdot s$ qubits. $\mathrm{tr}_{\mathbb F_{2^\ell}/\mathbb F_2}(x)=\sum_{j<\ell}x^{2^j}$ (computed in $F$, a bit on the subfield $\{x^{2^\ell}=x\}$). $\mathrm{wt}(n)$ is the binary digit sum. $\ell_n=\min\{j\ge1:2^jn\equiv n\bmod q-1\}$ (Eq. (22)); $\Gamma$ = the smallest representatives of the 2-cyclotomic cosets of $\{1,\dots,q-2\}$ modulo $q-1$ together with $q-1$ as its own coset (reading of Theorem 3.9). Gates: $U_7^\beta=(-1)^{\mathrm{tr}(\beta\gamma^7)}$, the norm gate $(-1)^{[\gamma\ne0]}$, $\mathrm{CCZ}^\beta=(-1)^{\mathrm{tr}(\beta\eta_1\eta_2\eta_3)}$; qudit basis kets in the qubit expansion; self-dual families $\mathrm{tr}(\alpha_i\alpha_j)=\delta_{ij}$.
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Secs. 3.1-3.2, pp. 13-23, Eqs. (12), (16), (22)-(26), (34), (58)

import Mathlib
import Definitions.hex_58.hex_a4.Def_GongMSD_Qubits

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-!
# Galois qudits over `F_{2^s}`, their qubit expansion, and single-qudit gates

arXiv:2608.09727v1, Sec. 3.1-3.2 (pp. 13-23), Eqs. (12), (16), (18)-(26), (33)-(35), (58).

* `F = GaloisField 2 s` (`q = 2^s`); `tr = tr_{F_q/F_2}` is `Algebra.trace (ZMod 2) F`.
* A Galois qudit is `s` qubits through an `F_2`-basis `B = (α_1,…,α_s)` of `F`: the qubit string
  `b` is the field element `γ = Σ_i b_i α_i` (p. 15). A diagonal qudit gate `|γ⟩ ↦ (-1)^{f(γ)}|γ⟩`
  becomes the `s`-qubit diagonal gate with entries `(-1)^{f(Σ_i b_i α_i)}`; `r` qudits become the
  qubits `Fin r × Fin s` (qudit `j`, basis index `i`).
* `trL l x = Σ_{j<l} x^{2^j}` is `tr_{F_{2^l}/F_2}` on the subfield `F_{2^l} = {x : x^{2^l} = x}`
  (Eq. (23)); it is an element of `F`, equal to `0` or `1` on that subfield, read as a bit by
  `toBit`.
* `binWt n` is the Hamming weight of the binary expansion of `n` (`wt(n)`).
* `cosetSize s n = ℓ_n = min{j ≥ 1 : 2^j n ≡ n mod q-1}` (Eq. (22)); `IsCosetRep s i` says `i` is
  the smallest element of its coset; `cosetReps s` is `Γ`: the smallest representatives of the
  cosets of `{1,…,q-2}` together with `q-1` (the norm term `γ^{q-1}`, its own coset), see the
  reading recorded for Theorem 3.9.
* Gates: `U_7^β` (Eq. (34)), the norm gate (Eq. (58)), the three-qudit `CCZ^β` (Eqs. (12), (16)).
-/

/-- The field `F_{2^s}`. -/
abbrev BinField (s : ℕ) := GaloisField 2 s

/-- `F_{2^s}` is a finite type (Mathlib provides only `Finite`). -/
noncomputable instance instFintypeBinField (s : ℕ) : Fintype (GaloisField 2 s) :=
  Fintype.ofFinite _

/-- Decidable equality on `F_{2^s}` (classical). -/
noncomputable instance instDecEqBinField (s : ℕ) : DecidableEq (GaloisField 2 s) :=
  Classical.decEq _

/-- `tr_{F/F_2}`. -/
def tr {F : Type*} [Field F] [Algebra (ZMod 2) F] (x : F) : ZMod 2 := Algebra.trace (ZMod 2) F x

/-- `tr_{F_{2^l}/F_2}(x) = Σ_{j<l} x^{2^j}`, computed in `F`. -/
def trL {F : Type*} [Field F] (l : ℕ) (x : F) : F := ∑ j ∈ Finset.range l, x ^ (2 ^ j)

/-- Read an element of `F` as a bit: `0 ↦ 0`, anything else `↦ 1` (used on `{0, 1} ⊆ F`). -/
def toBit {F : Type*} [Field F] [DecidableEq F] (x : F) : ZMod 2 := if x = 0 then 0 else 1

/-- `wt(n)`: Hamming weight of the binary expansion of `n`. -/
def binWt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- `ℓ_n = min{j ≥ 1 : 2^j n ≡ n (mod 2^s - 1)}` (Eq. (22)). -/
def cosetSize (s n : ℕ) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ 2 ^ j * n % (2 ^ s - 1) = n % (2 ^ s - 1)}

/-- `i` is the smallest element of its 2-cyclotomic coset `{2^j i mod 2^s - 1}`. -/
def IsCosetRep (s i : ℕ) : Prop := ∀ j < s, i ≤ 2 ^ j * i % (2 ^ s - 1)

instance (s i : ℕ) : Decidable (IsCosetRep s i) := by
  unfold IsCosetRep; infer_instance

/-- `Γ`: smallest representatives of the 2-cyclotomic cosets of `{1,…,q-2}` modulo `q - 1`,
together with `q - 1` (`q = 2^s`). -/
def cosetReps (s : ℕ) : Finset ℕ :=
  ((Finset.Ico 1 (2 ^ s - 1)).filter (IsCosetRep s)) ∪ {2 ^ s - 1}

/-- The field element `Σ_i b_i α_i` of the qubit string `b` in the basis `B`. -/
def quditVal {s : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F] (B : Module.Basis (Fin s) (ZMod 2) F)
    (b : Fin s → ZMod 2) : F :=
  B.equivFun.symm b

/-- The `s`-qubit expansion, in the basis `B`, of the single-qudit gate `|γ⟩ ↦ (-1)^{f(γ)}|γ⟩`. -/
def quditSignGate {s : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (B : Module.Basis (Fin s) (ZMod 2) F) (f : F → ZMod 2) : QOp (Fin s) :=
  signGate fun b => f (quditVal B b)

/-- The `r·s`-qubit expansion (qubits `Fin r × Fin s`) of the `r`-qudit gate
`|γ⟩ ↦ (-1)^{f(γ)}|γ⟩`. -/
def multiQuditSignGate {r s : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (B : Module.Basis (Fin s) (ZMod 2) F) (f : (Fin r → F) → ZMod 2) : QOp (Fin r × Fin s) :=
  signGate fun x => f fun j => quditVal B fun i => x (j, i)

/-- `U_7^β : |γ⟩ ↦ (-1)^{tr(βγ^7)}|γ⟩` (Eq. (34)), expanded in the basis `B`. -/
def u7Gate {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) (β : BinField s) : QOp (Fin s) :=
  quditSignGate B fun γ => tr (β * γ ^ 7)

/-- The norm gate `|γ⟩ ↦ (-1)^{Nm(γ)}|γ⟩ = (-1)^{[γ ≠ 0]}|γ⟩` (Eq. (58)), expanded in `B`. -/
def normGate {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) : QOp (Fin s) :=
  quditSignGate B fun γ => toBit (γ ^ (2 ^ s - 1))

/-- The three-qudit gate `CCZ^β : |η₁⟩|η₂⟩|η₃⟩ ↦ (-1)^{tr(β η₁η₂η₃)}` (Eqs. (12), (16)) expanded
in `B`; `CCZ = CCZ^1`. -/
def quditCCZ {s : ℕ} (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) (β : BinField s) :
    QOp (Fin 3 × Fin s) :=
  multiQuditSignGate B fun η => tr (β * η 0 * η 1 * η 2)

/-- The computational basis state `|v_1⟩…|v_r⟩` of `r` qudits, as a qubit vector (qubits
`Fin r × Fin s`, qudit `j` expanded in `B`). -/
def quditKet {r s : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F] (B : Module.Basis (Fin s) (ZMod 2) F)
    (v : Fin r → F) : QBits (Fin r × Fin s) → ℂ :=
  fun b => if b = (fun p => B.equivFun (v p.1) p.2) then 1 else 0

/-- A self-dual family: `tr(α_i α_j) = δ_{ij}`. -/
def IsSelfDual {s : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F] (α : Fin s → F) : Prop :=
  ∀ i j, tr (α i * α j) = if i = j then 1 else 0

end GongMSD


