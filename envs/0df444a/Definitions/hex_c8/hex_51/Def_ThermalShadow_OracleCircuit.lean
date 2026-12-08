-- Prove2me | Definitions.hex_c8.hex_51.Def_ThermalShadow_OracleCircuit
-- name    : ThermalShadow_OracleCircuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:40.16575+00:00
-- url     : https://prove2.me/theorems/c8514401-d681-50fb-9fa6-ab4b6347565a
-- title:
--   Black-box oracle circuits with Hamiltonian-time and block-encoding cost, block-encodings, implemented instruments and diamond-norm closeness
-- statement:
--   * An $a$-qubit **unitary block-encoding** of $A$ is a unitary $U$ on $(\mathbb C^2)^{\otimes a}\otimes\mathbb C^\iota$ with $(\langle0^a|\otimes I)U(|0^a\rangle\otimes I)=A$.
--   * A **black-box oracle circuit** on a $q$-qubit workspace and the system is a finite list of operations:
--     - any fixed unitary on workspace $\otimes$ system (free);
--     - $e^{iHt}$ on the system, controlled by a workspace qubit, for any real $t$ (cost $|t|$ Hamiltonian-simulation time);
--     - $U$ or $U^\dagger$, controlled by a workspace qubit and acting on $a$ chosen workspace qubits and the system (cost one block-encoding use).
--
--     The circuit is fixed before $H$ and $A$ are given, so its free gates cannot depend on them. $H$ and $A$ are reached only through the two oracles.
--   * **Semantics.** The operations are applied in list order to the workspace in $|0^q\rangle$ and the system. The workspace is then measured in the computational basis. Outcome $x$ leaves the system operator $K_x=(\langle x|\otimes I)W(|0^q\rangle\otimes I)$, where $W$ is the circuit's unitary. With a classical decoding $\mathrm{dec}$ of the outcomes, the circuit implements the instrument $o\mapsto(\sigma\mapsto\sum_{\mathrm{dec}(x)=o}K_x\sigma K_x^\dagger)$.
--   * **Costs.** The block-encoding uses are counted; the Hamiltonian-simulation time is $\sum|t|$; the number of ancillas is $q$.
--   * **Closeness.** Two instruments $\Phi,\Psi$ are $\varepsilon$-close in diamond norm if, for every reference dimension $r$ and every density matrix $\rho$ on $\mathbb C^r\otimes\mathbb C^\iota$, $\sum_o\|(\mathrm{id}_r\otimes\Phi_o)(\rho)-(\mathrm{id}_r\otimes\Psi_o)(\rho)\|_1\le\varepsilon$. This is the diamond norm, with the full trace norm, of the difference of the two maps into system $\otimes$ classical outcome register.
--
--   **Formalization Note** Measurements are deferred to the end of each circuit, and post-processing is classical. Controlled-$e^{iHt}$ with the control set to $|1\rangle$ gives the uncontrolled evolution, and likewise for $U$. The closeness is stated as a universal bound, so no supremum junk value occurs.
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, access model, Section 1.2, p. 4; Lemma 1, p. 8; Lemma 3, p. 12

import Mathlib
import Definitions.hex_d2.hex_ea.Def_ThermalShadow_Basic

/-!
# Black-box oracle circuits with Hamiltonian-time and block-encoding cost, the instrument they
implement, block-encodings and diamond-norm closeness of instruments

Chen, Gilyén, arXiv:2603.16845v2: access model (Section 1.2, p. 4), block-encodings (Theorem 1,
p. 4; Lemma 1, p. 8; Lemma 3, p. 12), diamond norm (Lemma 1, p. 8; Lemma 3, p. 12).

* `IsBlockEncoding U A`: `U` is a unitary on `(ℂ²)^{⊗a} ⊗ ℂ^ι` with
  `(⟨0^a| ⊗ I) U (|0^a⟩ ⊗ I) = A` (an `a`-qubit unitary block-encoding; it forces `‖A‖ ≤ 1`).
* An `OracleCircuit ι a q` is a finite list of operations on a `q`-qubit workspace `Qb q` and the
  system `ℂ^ι`. Its operations are:
  - `gate V`: any fixed unitary `V` on workspace ⊗ system. It is free, and it cannot depend on `H`
    or `A`, because the circuit is fixed before `H` and `A` are given.
  - `ham c t`: `e^{iHt}` on the system, controlled by workspace qubit `c`, for any real `t`. Its
    cost is `|t|` Hamiltonian-simulation time.
  - `be c anc h dag`: the block-encoding `U` of `A` (or `U†` if `dag`), controlled by workspace
    qubit `c`, acting on the `a` workspace qubits `anc` and on the system. It costs one
    block-encoding use.

  `H` and `A` are reached only through these two oracles (black box).
* Semantics (`circUnitary`): the operations are applied in list order. The workspace starts in
  `|0^q⟩` and is measured in the computational basis at the end. The outcome `x ∈ Qb q` occurs with
  the post-measurement system operator `K_x = (⟨x| ⊗ I) W (|0^q⟩ ⊗ I)`, where `W` is the circuit's
  unitary (`circKraus`). A classical decoding `dec : Qb q → O` turns this into an instrument with
  outcomes in `O`: `circInstr C H U dec o σ = ∑_{x : dec x = o} K_x σ K_x†`.
* `ancillaCount` is `q`. `beUses C` counts the block-encoding uses. `hamTime C = ∑ |t|` is the
  total Hamiltonian-simulation time.
* `InstrClose ε Φ Ψ`: for every reference dimension `r` and every density matrix `ρ` on
  `ℂ^r ⊗ ℂ^ι`, `∑_o ‖(id_r ⊗ Φ_o)(ρ) − (id_r ⊗ Ψ_o)(ρ)‖₁ ≤ ε`. This is the diamond-norm bound
  `‖Φ − Ψ‖⋄ ≤ ε` for the two maps into system ⊗ classical outcome register, with the full (not
  halved) trace norm. It is stated as a universal bound, so no supremum junk value arises.
-/

namespace ThermalShadow

open Matrix

/-- The computational basis of `q` qubits. -/
abbrev Qb (q : ℕ) := Fin q → Bool

/-- The all-zero basis string `0^q`. -/
def zeroQb (q : ℕ) : Qb q := fun _ => false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `U` is an `a`-qubit unitary block-encoding of `A`: `U` is unitary and
`(⟨0^a| ⊗ I) U (|0^a⟩ ⊗ I) = A`. -/
def IsBlockEncoding {a : ℕ} (U : Matrix (Qb a × ι) (Qb a × ι) ℂ) (A : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Qb a × ι) ℂ ∧ ∀ i j, U (zeroQb a, i) (zeroQb a, j) = A i j

/-- One operation of a black-box oracle circuit on a `q`-qubit workspace and the system `ℂ^ι`,
with an `a`-qubit block-encoding oracle. -/
inductive OracleOp (ι : Type) [Fintype ι] [DecidableEq ι] (a q : ℕ)
  /-- A fixed unitary on workspace ⊗ system (free). -/
  | gate (V : Matrix.unitaryGroup (Qb q × ι) ℂ)
  /-- `e^{iHt}` on the system, controlled by workspace qubit `c` (cost `|t|`). -/
  | ham (c : Fin q) (t : ℝ)
  /-- The block-encoding `U` (or `U†` if `dag`), controlled by workspace qubit `c`, on the
  workspace qubits `anc` and the system (cost one use). -/
  | be (c : Fin q) (anc : Fin a ↪ Fin q) (hc : c ∉ Set.range anc) (dag : Bool)

/-- A black-box oracle circuit: a finite list of operations, applied in list order. -/
abbrev OracleCircuit (ι : Type) [Fintype ι] [DecidableEq ι] (a q : ℕ) := List (OracleOp ι a q)

open Classical in
/-- The matrix of one operation, given the Hamiltonian `H` and the block-encoding unitary `U`. -/
noncomputable def OracleOp.mat {a q : ℕ} (H : Matrix ι ι ℂ) (U : Matrix (Qb a × ι) (Qb a × ι) ℂ) :
    OracleOp ι a q → Matrix (Qb q × ι) (Qb q × ι) ℂ
  | .gate V => (V : Matrix (Qb q × ι) (Qb q × ι) ℂ)
  | .ham c t => Matrix.of fun x y =>
      if x.1 = y.1 then
        (if x.1 c then mexp ((Complex.I * (t : ℂ)) • H) x.2 y.2 else (1 : Matrix ι ι ℂ) x.2 y.2)
      else 0
  | .be c anc _ dag => Matrix.of fun x y =>
      if x.1 c then
        (if ∀ p, p ∉ Set.range anc → x.1 p = y.1 p then
          (if dag then Uᴴ else U) (x.1 ∘ anc, x.2) (y.1 ∘ anc, y.2) else 0)
      else (if x = y then 1 else 0)

/-- The unitary `W` of a circuit: the product of its operations, the first operation rightmost. -/
noncomputable def circUnitary {a q : ℕ} (C : OracleCircuit ι a q) (H : Matrix ι ι ℂ)
    (U : Matrix (Qb a × ι) (Qb a × ι) ℂ) : Matrix (Qb q × ι) (Qb q × ι) ℂ :=
  (C.map (OracleOp.mat H U)).reverse.prod

/-- The post-measurement system operator `K_x = (⟨x| ⊗ I) W (|0^q⟩ ⊗ I)` for the workspace outcome
`x`. -/
noncomputable def circKraus {a q : ℕ} (C : OracleCircuit ι a q) (H : Matrix ι ι ℂ)
    (U : Matrix (Qb a × ι) (Qb a × ι) ℂ) (x : Qb q) : Matrix ι ι ℂ :=
  Matrix.of fun i j => circUnitary C H U (x, i) (zeroQb q, j)

open Classical in
/-- The instrument implemented by the circuit with classical decoding `dec`: outcome `o` maps
`σ` to `∑_{x : dec x = o} K_x σ K_x†`. -/
noncomputable def circInstr {a q : ℕ} {O : Type*} (C : OracleCircuit ι a q) (H : Matrix ι ι ℂ)
    (U : Matrix (Qb a × ι) (Qb a × ι) ℂ) (dec : Qb q → O) (o : O) (σ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x => dec x = o), circKraus C H U x * σ * (circKraus C H U x)ᴴ

/-- The cost of one operation in block-encoding uses. -/
def OracleOp.beCost {a q : ℕ} : OracleOp ι a q → ℕ
  | .be .. => 1
  | _ => 0

/-- The cost of one operation in Hamiltonian-simulation time. -/
def OracleOp.timeCost {a q : ℕ} : OracleOp ι a q → ℝ
  | .ham _ t => |t|
  | _ => 0

/-- The number of uses of the block-encoding (`U`, `U†` or controlled versions). -/
def beUses {a q : ℕ} (C : OracleCircuit ι a q) : ℕ := (C.map OracleOp.beCost).sum

/-- The total Hamiltonian-simulation time `∑ |t|`. -/
def hamTime {a q : ℕ} (C : OracleCircuit ι a q) : ℝ := (C.map OracleOp.timeCost).sum

/-- `(id_r ⊗ Φ)(ρ)` for a map `Φ` on system matrices applied blockwise: the `(a, b)` block of the
output is `Φ` applied to the `(a, b)` block of `ρ` (this is `id ⊗ Φ` for linear `Φ`). -/
noncomputable def idTensor {r : Type*} (Φ : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (ρ : Matrix (r × ι) (r × ι) ℂ) : Matrix (r × ι) (r × ι) ℂ :=
  Matrix.of fun x y => Φ (Matrix.of fun i j => ρ (x.1, i) (y.1, j)) x.2 y.2

/-- Diamond-norm closeness of two instruments with outcomes in `O`: for every reference dimension
`r` and density matrix `ρ` on `ℂ^r ⊗ ℂ^ι`, `∑_o ‖(id ⊗ Φ_o)(ρ) − (id ⊗ Ψ_o)(ρ)‖₁ ≤ ε`. -/
def InstrClose {O : Type*} [Fintype O] (ε : ℝ) (Φ Ψ : O → Matrix ι ι ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ (r : ℕ) (ρ : Matrix (Fin r × ι) (Fin r × ι) ℂ), IsDensity ρ →
    ∑ o, traceNorm (idTensor (Φ o) ρ - idTensor (Ψ o) ρ) ≤ ε

end ThermalShadow


