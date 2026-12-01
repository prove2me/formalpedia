-- Prove2me | Definitions.hex_dc.hex_2a.Def_QFairEx_Code
-- name    : QFairEx_Code
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:11:58.433605+00:00
-- url     : https://prove2.me/theorems/dc2a2a7d-b5b1-57d9-9d52-86e802f2f352
-- title:
--   The code interface of Definition 3.16: encoder, decoder, transversal gates, classical measurement decoder
-- statement:
--   **Definition 3.16 (Code interface and conventions).** "Let $\mathsf{QECC}$ be an $[[\ell_{code},1,d_{code}]]$ stabilizer code with $\ell_{code}=\mathrm{poly}(\kappa)$ and $d_{code}\ge 12\kappa+1$. Its encoding isometry $\mathsf{QECC.Enc}$ maps one logical qubit to a block of $\ell_{code}$ physical qubits. Its decoding channel $\mathsf{QECC.Dec}$ corrects the linear span of Pauli errors of weight at most $t_{corr}:=\lfloor(d_{code}-1)/2\rfloor\ge 6\kappa$."
--
--   **Data** (`Code`): the length $\ell_{code}$ (`len`) and distance $d_{code}$ (`dist`); the encoding matrix `enc` from one qubit to $\ell_{code}$ qubits; Kraus operators `decK` of the decoding channel; the classical decoder $\mathsf{QECC.Dec}_Z:\{0,1\}^{\ell_{code}}\to\{0,1\}$ (`decZ`); and two Paulis modulo phase `pX`, `pZ` on a block, whose $i$-th coordinates are the $i$-th physical gates of $\mathsf{QECC.Trans}(X)$ and $\mathsf{QECC.Trans}(Z)$ ("for $G\in\{I,X,Z\}$, each $G_i$ is a Pauli"; "the $G_i$ need not be identical"). They are also the representatives $\overline X=\bigotimes_i\mathsf{Trans}(X)_i$, $\overline Z=\bigotimes_i\mathsf{Trans}(Z)_i$ of (3.18), and `rep` gives $\overline{X^xZ^z}=\overline X^{\,x}\,\overline Z^{\,z}$.
--
--   Derived: `decode` (the channel $\mathsf{Dec}$ on one block), `tcorr`, the blockwise maps $\mathsf{Enc}^{\otimes J}$ (`encPow`) and $\mathsf{Dec}^{\otimes J}$ (`decPow`), and `trans G i`, the $i$-th physical coordinate of $\mathsf{QECC.Trans}(G)$ for a logical gate $G\in\{I,X,Z,H,\mathrm{CNOT}\}$ (`LGate`): the Pauli `pX i` or `pZ i` on the block of the wire for $X$, $Z$; a Hadamard on the $i$-th qubit of the block for $H$; a CNOT between the $i$-th qubits of the two blocks for $\mathrm{CNOT}$.
--
--   **Conditions** (`Code.IsValid κ`):
--   1. $\mathsf{Enc}$ is an isometry and $\mathsf{Dec}$ is trace preserving.
--   2. $d_{code}\ge12\kappa+1$; the code space is the joint $+1$ eigenspace of $\ell_{code}-1$ commuting Pauli operators (stabilizer code encoding one qubit); every Pauli of weight $<d_{code}$ acts on the code space as a scalar (distance).
--   3. For all Paulis $E,E'$ of weight $\le t_{corr}$ there is a scalar $c$ with $\mathsf{Dec}\big(E\,\mathsf{Enc}\,X\,\mathsf{Enc}^\dagger E'^\dagger\big)=c\,X$ for every $2\times2$ matrix $X$ ($\mathsf{Dec}$ corrects the linear span of these errors).
--   4. (3.17): $\overline X\,\mathsf{Enc}=c\,\mathsf{Enc}\,X$ and $\overline Z\,\mathsf{Enc}=c'\,\mathsf{Enc}\,Z$ for scalars $c,c'$ (Paulis are taken modulo phase); $H^{\otimes\ell_{code}}\mathsf{Enc}=\mathsf{Enc}\,H$; and $\big(\prod_i\mathrm{CNOT}_{(0,i)\to(1,i)}\big)\mathsf{Enc}^{\otimes2}=\mathsf{Enc}^{\otimes2}\,\mathrm{CNOT}$.
--   5. Item 2 of the definition (computational-basis measurement): for all Paulis $E,E'$ of weight $\le t_{corr}$, every $X$ and every bit $y$, $\sum_{v:\,\mathsf{Dec}_Z(v)=y}\langle v|E\,\mathsf{Enc}X\mathsf{Enc}^\dagger E'^\dagger|v\rangle=\langle y|\mathsf{Dec}(E\,\mathsf{Enc}X\mathsf{Enc}^\dagger E'^\dagger)|y\rangle$. Being bilinear in the errors and linear in $X$, this gives the agreement "including the conditional states of all other registers".
--
--   **Reading notes.** Efficiency of the encoder, decoder and classical interfaces is not part of this definition (it is not needed for an information-theoretic bound at a fixed $\kappa$). The transversal coordinates of $H$ and $\mathrm{CNOT}$ are taken to be $H$ and $\mathrm{CNOT}$ on the corresponding physical qubits, as in footnote 2 and as Protocol 6.7 requires; only the Pauli coordinates may vary with $i$.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), §3.7, Definition 3.16 (p.17), equations (3.17), (3.18); footnote 2 (p.34)

import Mathlib
import Definitions.hex_4c.hex_92.Def_QFairEx_GateOps

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition (Bits)

/-!
# The code interface of Definition 3.16

Chung, Lee, Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of
2026-11-02, sha256 0099b883…), §3.7, Definition 3.16 (p.17, "Code interface and conventions").
-/

/-- The number of wires on which a Pauli is not the identity. -/
def Pad.weight {ι : Type} [Fintype ι] (P : Pad ι) : ℕ :=
  (Finset.univ.filter (fun k => P k ≠ (false, false))).card

/-- The single-qubit gates `X`, `Z`, `H` on a qubit with basis `Bool`. -/
def qubitX : Matrix Bool Bool ℂ := fun a b => if a = !b then 1 else 0

def qubitZ : Matrix Bool Bool ℂ := fun a b => if a = b then (if a = true then -1 else 1) else 0

def qubitH : Matrix Bool Bool ℂ :=
  fun a b => (if a = true ∧ b = true then (-1 : ℂ) else 1) / (Real.sqrt 2 : ℂ)

/-- **A logical gate on wires `ι`**: the gate set `{I, X, Z, H, CNOT}` of the compiled
verification circuits (§6.2) and of the transversal interface (Definition 3.16, item 1). -/
inductive LGate (ι : Type) : Type
  | id : LGate ι
  | X (a : ι) : LGate ι
  | Z (a : ι) : LGate ι
  | H (a : ι) : LGate ι
  | CNOT (c t : ι) : LGate ι

/-- The operator of a logical gate. -/
def LGate.op {ι : Type} [Fintype ι] [DecidableEq ι] : LGate ι → Matrix (ι → Bool) (ι → Bool) ℂ
  | LGate.id => 1
  | LGate.X a => pauliOp (fun k => if k = a then (true, false) else (false, false))
  | LGate.Z a => pauliOp (fun k => if k = a then (false, true) else (false, false))
  | LGate.H a => hadOp (fun k => k = a)
  | LGate.CNOT c t => cnotOp c t

/-- **The data of the code interface** (Definition 3.16).

* `len` is `ℓ_code`; `dist` is `d_code`.
* `enc` is the encoding isometry `QECC.Enc` from one logical qubit (basis `Bool`) to a block of
  `len` physical qubits.
* `decK` are Kraus operators of the decoding channel `QECC.Dec` (any channel has such a family).
* `decZ` is the classical decoder `QECC.Dec_Z : {0,1}^{ℓ_code} → {0,1}`.
* `pX i`, `pZ i` are the `i`-th physical coordinates of `QECC.Trans(X)` and `QECC.Trans(Z)`:
  single-qubit Paulis modulo global phase ("for `G ∈ {I, X, Z}`, each `G_i` is a Pauli"; "the
  `G_i` need not be identical"). They are also the representatives `X̄ = ⊗_i Trans(X)_i`,
  `Z̄ = ⊗_i Trans(Z)_i` of (3.18). -/
structure Code where
  len : ℕ
  dist : ℕ
  enc : Matrix (Bits len) Bool ℂ
  DecIdx : Type
  [fintypeDecIdx : Fintype DecIdx]
  decK : DecIdx → Matrix Bool (Bits len) ℂ
  decZ : Bits len → Bool
  pX : Pad (Fin len)
  pZ : Pad (Fin len)

attribute [instance] Code.fintypeDecIdx

namespace Code

variable (Q : Code)

/-- The decoding channel `QECC.Dec` on one block. -/
def decode (Y : Matrix (Bits Q.len) (Bits Q.len) ℂ) : Matrix Bool Bool ℂ :=
  ∑ k : Q.DecIdx, Q.decK k * Y * (Q.decK k).conjTranspose

/-- The correction radius `t_corr = ⌊(d_code − 1)/2⌋`. -/
def tcorr : ℕ := (Q.dist - 1) / 2

/-- The representative `P̄ = X̄^x Z̄^z` of the single-qubit Pauli `X^x Z^z` (3.18). -/
def rep (P : Bool × Bool) : Pad (Fin Q.len) :=
  fun i => (xor (P.1 && (Q.pX i).1) (P.2 && (Q.pZ i).1), xor (P.1 && (Q.pX i).2) (P.2 && (Q.pZ i).2))

/-- The `i`-th physical coordinate `G_i` of `QECC.Trans(G)`: a gate on the `i`-th physical
qubits of the blocks (Definition 3.16, item 1, read with Protocol 6.7, whose step 1(c) treats the
cases "`U` is a Pauli or a CNOT" and "`U = H_j`", and footnote 2 on p.34). -/
def trans {ι : Type} (G : LGate ι) (i : Fin Q.len) : PGate ι :=
  match G with
  | LGate.id => PGate.id
  | LGate.X a => PGate.pauli a (Q.pX i).1 (Q.pX i).2
  | LGate.Z a => PGate.pauli a (Q.pZ i).1 (Q.pZ i).2
  | LGate.H a => PGate.had a
  | LGate.CNOT c t => PGate.cnot c t

/-- `QECC.Enc^{⊗J}`: the blockwise encoding of a logical register with wires `J`; the physical
wires are `J × Fin len`. -/
def encPow (J : Type) [Fintype J] : Matrix (J × Fin Q.len → Bool) (J → Bool) ℂ :=
  fun v o => ∏ j : J, Q.enc (fun i => v (j, i)) (o j)

/-- `QECC.Dec^{⊗J}`: blockwise decoding. -/
def decPow (J : Type) [Fintype J] [DecidableEq J]
    (Y : Matrix (J × Fin Q.len → Bool) (J × Fin Q.len → Bool) ℂ) : Matrix (J → Bool) (J → Bool) ℂ :=
  fun o o' => ∑ k : J → Q.DecIdx, ∑ v : J × Fin Q.len → Bool, ∑ v' : J × Fin Q.len → Bool,
    (∏ j : J, Q.decK (k j) (o j) (fun i => v (j, i))) * Y v v' *
      star (∏ j : J, Q.decK (k j) (o' j) (fun i => v' (j, i)))

/-- **The conditions of Definition 3.16** for security parameter `κ`.

1. `enc` is an isometry and `decK` is a channel.
2. The code is an `⟦ℓ_code, 1, d_code⟧` stabilizer code with `d_code ≥ 12κ + 1`: the code space is
   the joint `+1` eigenspace of `ℓ_code − 1` commuting Pauli operators, and every Pauli of weight
   less than `d_code` acts on the code space as a scalar.
3. `QECC.Dec` corrects the linear span of the Pauli errors of weight at most `t_corr`.
4. (3.17) for `X`, `Z` (modulo global phase, as Paulis are taken modulo global phase), `H` and
   `CNOT`.
5. Item 2: measuring every physical qubit and applying `decZ` agrees with `QECC.Dec` followed by
   a logical computational-basis measurement on every correctable encoded operator. (The
   condition is bilinear in the errors and linear in the logical operator, so it gives the
   agreement jointly with all other registers.) -/
structure IsValid (κ : ℕ) : Prop where
  isometry : Q.enc.conjTranspose * Q.enc = 1
  dec_channel : ∑ k : Q.DecIdx, (Q.decK k).conjTranspose * Q.decK k = 1
  dist_ge : 12 * κ + 1 ≤ Q.dist
  stabilizer : ∃ (g : Fin (Q.len - 1) → Pad (Fin Q.len)) (s : Fin (Q.len - 1) → ℂ),
    (∀ j, (s j • pauliOp (g j)).IsHermitian ∧ (s j • pauliOp (g j)) * (s j • pauliOp (g j)) = 1) ∧
    (∀ j j', pauliOp (g j) * pauliOp (g j') = pauliOp (g j') * pauliOp (g j)) ∧
    Q.enc * Q.enc.conjTranspose =
      (List.ofFn (fun j => (1 / 2 : ℂ) • (1 + s j • pauliOp (g j)))).prod
  distance : ∀ P : Pad (Fin Q.len), P.weight < Q.dist →
    ∃ c : ℂ, Q.enc.conjTranspose * pauliOp P * Q.enc = c • (1 : Matrix Bool Bool ℂ)
  corrects : ∀ P P' : Pad (Fin Q.len), P.weight ≤ Q.tcorr → P'.weight ≤ Q.tcorr →
    ∃ c : ℂ, ∀ X : Matrix Bool Bool ℂ,
      Q.decode (pauliOp P * Q.enc * X * Q.enc.conjTranspose * (pauliOp P').conjTranspose) = c • X
  trans_X : ∃ c : ℂ, pauliOp Q.pX * Q.enc = c • (Q.enc * qubitX)
  trans_Z : ∃ c : ℂ, pauliOp Q.pZ * Q.enc = c • (Q.enc * qubitZ)
  trans_H : hadOp (fun _ : Fin Q.len => True) * Q.enc = Q.enc * qubitH
  trans_CNOT :
    ((List.finRange Q.len).map (fun i => cnotOp ((false, i) : Bool × Fin Q.len) (true, i))).prod *
        Q.encPow Bool = Q.encPow Bool * cnotOp false true
  dec_Z : ∀ P P' : Pad (Fin Q.len), P.weight ≤ Q.tcorr → P'.weight ≤ Q.tcorr →
    ∀ (X : Matrix Bool Bool ℂ) (y : Bool),
      (∑ v : Bits Q.len, if Q.decZ v = y
        then (pauliOp P * Q.enc * X * Q.enc.conjTranspose * (pauliOp P').conjTranspose) v v else 0) =
      Q.decode (pauliOp P * Q.enc * X * Q.enc.conjTranspose * (pauliOp P').conjTranspose) y y

end Code

end QFairEx


