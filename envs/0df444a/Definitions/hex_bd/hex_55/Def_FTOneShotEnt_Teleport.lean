-- Prove2me | Definitions.hex_bd.hex_55.Def_FTOneShotEnt_Teleport
-- name    : FTOneShotEnt_Teleport
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:31.131376+00:00
-- url     : https://prove2.me/theorems/bd5551ec-c38b-5da6-b860-b40fc9933605
-- title:
--   $C$-rectangles and the gate-teleportation substitution $C \cap \mathcal R_j \mapsto C_{\rm tele}(C_j)$ (Fig. 25)
-- statement:
--   The gate-teleportation circuits of Fig. 25 and the substitution of Lemma 7.1.1.
--
--   **$C$-rectangles.** For a one- or two-qubit Clifford unitary $C$, a $C$-rectangle of a Clifford circuit is a rectangle $\mathcal R(\Omega,t,10)$ with $|\Omega|\in\{1,2\}$ whose first layer applies $C$ to $\Omega$ and whose other nine layers are identities on $\Omega$ (p. 60).
--
--   **Gate teleportation $C_{\rm tele}(C)$ (Fig. 25).** For a single-qubit $C$ on $q$ with auxiliary qubits $a_1,a_2$ (in this order on a line), the ten layers are: prepare $a_1,a_2$ in $|0\rangle$; $H$ on $a_1$; $\mathrm{CNOT}$ from $a_1$ to $a_2$ (a Bell pair); $C$ on $a_2$ (the Choi state $|\Psi_C\rangle$); $\mathrm{CNOT}$ from $q$ to $a_1$; $H$ on $q$; measure $q$ and $a_1$ (outcomes $m_1,m_2$); re-prepare $q,a_1$ in $|0\rangle$ and apply the correction $C Z^{m_1}X^{m_2}C^\dagger$ to $a_2$; $\mathrm{SWAP}(a_1,a_2)$; $\mathrm{SWAP}(q,a_1)$. For a two-qubit $C$ on $(q_1,q_2)$ with auxiliary qubits $b_1,\dots,b_4$ (line order $q_1,b_1,b_2,b_3,b_4,q_2$), two Bell pairs $(b_1,b_2)$, $(b_4,b_3)$ are prepared, $C$ acts on $(b_2,b_3)$, $(q_1,b_1)$ and $(q_2,b_4)$ are Bell-measured (outcomes $m_1,m_2$ and $m_4,m_3$), the measured qubits are re-prepared, the correction $C(Z^{m_1}X^{m_2}\otimes Z^{m_4}X^{m_3})C^\dagger$ acts on $(b_2,b_3)$, and two layers of nearest-neighbour SWAPs move the outputs back to $q_1,q_2$. Both circuits have depth $10$ and, for every outcome, act as $C$ on the data qubits and return the auxiliary qubits to $|0\rangle$.
--
--   **Substitution.** $\tilde C$ is obtained from $C$ by replacing the subcircuits $C\cap\mathcal R_j$ of pairwise disjoint $C$-rectangles by $C_{\rm tele}(C_j)$, with fresh auxiliary qubits: $\tilde C$ is well formed, has the depth of $C$, coincides with $C_{\rm tele}(C_j)$ on the region of each rectangle, applies the gates of $C$ elsewhere, and idles on all other qubits.
--
--   This substitution turns a 1D Clifford circuit into a "measurement-based" circuit of constant qubit lifespan (Section 7.2).
--
--   **Formalization Note** The Pauli corrections are the ones that make $C_{\rm tele}(C)$ act as $C$; they were checked numerically for every outcome. The SWAP gates of the last two layers are two-qubit Clifford unitaries. The first layer of a $C$-rectangle is the paper's layer $t+1$ (see Lemma 7.1.1).
-- source:
--   arXiv:2604.05870v1, Section 7.1, Fig. 25 and the definition of C-rectangles (p. 60), substitution and auxiliary qubits (p. 61)

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves

/-!
# Gate-teleportation substitution

Harley and König, arXiv:2604.05870v1, Section 7.1 (p. 60–61): `C`-rectangles (valid Clifford
subrectangles) and the depth-10 gate-teleportation circuits `C_tele(C)` of Fig. 25 for one- and
two-qubit Clifford unitaries `C`, and the circuit `C̃` obtained by substituting `C_tele(C_j)` for
the subcircuits `C ∩ R_j`.

A `C`-rectangle `R(Ω, t, 10)` uses the paper's coordinate `t` (see `Def_FTOneShotEnt_Moves`): its
operations are the paper's layers `t+1, …, t+10`, i.e. the `0`-indexed layers `t, …, t+9`; the
Clifford `C` acts in the paper's layer `t+1` and `Ω` idles in the layers `t+2, …, t+10` (the
paper's display "`C_t ∩ R = C`" is read with the first layer of `R`, see the theorem item).
The teleportation circuit occupies the same layers. Its layers (Fig. 25, with the measured
qubits re-initialized in `|0⟩` after measurement):
1. prepare the auxiliary qubits; 2.–3. `H` and `CNOT` create Bell pairs; 4. `C` on the
Bell-pair halves (Choi state `|Ψ_C⟩`); 5.–7. Bell measurements (`CNOT`, `H`, computational-basis
measurements); 8. re-preparation of the measured qubits and the adaptive Pauli correction;
9.–10. two layers of nearest-neighbour `SWAP` gates moving the output back to the original qubit.
-/

namespace FTOneShotEnt

open Matrix

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- `I ⊗ A`: the operator `A` on the qubits `V` embedded into `W ⊇ ι(V)`. -/
def liftOp (ι : V ↪ W) (A : Op V) : Op W :=
  Matrix.of fun i j => A (fun v => i (ι v)) (fun v => j (ι v)) *
    (if ∀ w, (∀ v, ι v ≠ w) → i w = j w then 1 else 0)

/-- Relabel a gate along an embedding of qubits (measurement labels are kept). -/
def Gate.map (ι : V ↪ W) : Gate V → Gate W
  | Gate.idle q => Gate.idle (ι q)
  | Gate.prep q => Gate.prep (ι q)
  | Gate.meas q l => Gate.meas (ι q) l
  | Gate.u1 q U => Gate.u1 (ι q) U
  | Gate.u2 q₁ q₂ U => Gate.u2 (ι q₁) (ι q₂) U
  | Gate.ctrl S U => Gate.ctrl (S.map ι) fun x => liftOp ι (U x)

/-- `Z^a X^b`. -/
def matZX (a b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if a = 1 then matZ else 1) * (if b = 1 then matX else 1)

/-- A gate-teleportation site: a `C`-rectangle `R(Ω, t, 10)` of the original circuit together with
the auxiliary qubits of the teleportation circuit and the labels of its Bell measurements.
`one t q U a₁ a₂ l₁ l₂`: a single-qubit Clifford `U` on `q`, auxiliary qubits `a₁, a₂` (Fig. 25a,
from top to bottom: `q, a₁, a₂`), measurement labels `l₁` (of `q`) and `l₂` (of `a₁`).
`two t q₁ q₂ U b₁ b₂ b₃ b₄ l₁ l₂ l₃ l₄`: a two-qubit Clifford `U` on `(q₁, q₂)`, auxiliary qubits
`b₁, …, b₄` (Fig. 25b, from top to bottom: `q₁, b₁, b₂, b₃, b₄, q₂`), measurement labels
`l₁, l₂, l₃, l₄` of `q₁, b₁, b₄, q₂` (the outcomes `m₁, …, m₄` of Fig. 25b). -/
inductive TeleSite (V W : Type*) where
  | one (t : ℕ) (q : V) (U : Matrix (Fin 2) (Fin 2) ℂ) (a₁ a₂ : W) (l₁ l₂ : ℕ)
  | two (t : ℕ) (q₁ q₂ : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (b₁ b₂ b₃ b₄ : W)
      (l₁ l₂ l₃ l₄ : ℕ)

namespace TeleSite

/-- The left-boundary wire index `t` of the rectangle. -/
def t : TeleSite V W → ℕ
  | one t _ _ _ _ _ _ => t
  | two t _ _ _ _ _ _ _ _ _ _ _ => t

/-- The qubits `Ω` of the rectangle. -/
def Ω : TeleSite V W → Finset V
  | one _ q _ _ _ _ _ => {q}
  | two _ q₁ q₂ _ _ _ _ _ _ _ _ _ => {q₁, q₂}

/-- The auxiliary qubits. -/
def aux : TeleSite V W → Finset W
  | one _ _ _ a₁ a₂ _ _ => {a₁, a₂}
  | two _ _ _ _ b₁ b₂ b₃ b₄ _ _ _ _ => {b₁, b₂, b₃, b₄}

/-- The measurement labels of the teleportation circuit. -/
def labels : TeleSite V W → List ℕ
  | one _ _ _ _ _ l₁ l₂ => [l₁, l₂]
  | two _ _ _ _ _ _ _ _ l₁ l₂ l₃ l₄ => [l₁, l₂, l₃, l₄]

/-- The rectangle `R(Ω, t, 10)`. -/
def rect (S : TeleSite V W) : Rect V := ⟨S.Ω, S.t, 10⟩

/-- All qubits of the teleportation circuit. -/
def qubits (ι : V ↪ W) (S : TeleSite V W) : Finset W := S.Ω.map ι ∪ S.aux

/-- The location (`0`-indexed layer `s`, qubit `w`) of `C̃` lies in the operation region of the
teleportation circuit. -/
def Covers (ι : V ↪ W) (S : TeleSite V W) (s : ℕ) (w : W) : Prop :=
  S.t ≤ s ∧ s < S.t + 10 ∧ w ∈ S.qubits ι

/-- The rectangle is a `C`-rectangle of `C` (p. 60): depth 10, the Clifford `C` in its first layer
and identities in the other nine. -/
def IsCRectIn (C : Circuit V) : TeleSite V W → Prop
  | one t q U _ _ _ _ => IsClifford1 U ∧ t + 10 ≤ C.depth ∧ Gate.u1 q U ∈ C.layerAt t ∧
      ∀ s, 1 ≤ s → s ≤ 9 → Gate.idle q ∈ C.layerAt (t + s)
  | two t q₁ q₂ U _ _ _ _ _ _ _ _ => q₁ ≠ q₂ ∧ IsClifford2 U ∧ t + 10 ≤ C.depth ∧
      Gate.u2 q₁ q₂ U ∈ C.layerAt t ∧
      ∀ s, 1 ≤ s → s ≤ 9 → Gate.idle q₁ ∈ C.layerAt (t + s) ∧ Gate.idle q₂ ∈ C.layerAt (t + s)

/-- The auxiliary qubits are distinct and are not qubits of the original circuit. -/
def AuxValid (ι : V ↪ W) : TeleSite V W → Prop
  | one _ _ _ a₁ a₂ _ _ => a₁ ≠ a₂ ∧ (∀ v, ι v ≠ a₁) ∧ ∀ v, ι v ≠ a₂
  | two _ _ _ _ b₁ b₂ b₃ b₄ _ _ _ _ => [b₁, b₂, b₃, b₄].Nodup ∧ ∀ v, ι v ∉ [b₁, b₂, b₃, b₄]

/-- Layer `s` (`0 ≤ s ≤ 9`, at the `0`-indexed layer `t + s`) of the teleportation circuit
`C_tele(C)` of Fig. 25. The adaptive correction in layer `7` reads the outcomes of the Bell
measurements of layer `6`: for one qubit, `C Z^{m₁} X^{m₂} C†` on `a₂` with `m₁` the outcome of
`q` and `m₂` that of `a₁`; for two qubits, `C (Z^{m₁}X^{m₂} ⊗ Z^{m₄}X^{m₃}) C†` on `(b₂, b₃)` with
`m₁, m₂, m₃, m₄` the outcomes of `q₁, b₁, b₄, q₂`. These are the Pauli corrections that make
`C_tele(C)` act as `C`. -/
noncomputable def teleLayer (ι : V ↪ W) : TeleSite V W → ℕ → List (Gate W)
  | one _ q U a₁ a₂ l₁ l₂, s =>
    let p := ι q
    match s with
    | 0 => [Gate.idle p, Gate.prep a₁, Gate.prep a₂]
    | 1 => [Gate.idle p, Gate.u1 a₁ matH, Gate.idle a₂]
    | 2 => [Gate.idle p, Gate.u2 a₁ a₂ matCNOT]
    | 3 => [Gate.idle p, Gate.idle a₁, Gate.u1 a₂ U]
    | 4 => [Gate.u2 p a₁ matCNOT, Gate.idle a₂]
    | 5 => [Gate.u1 p matH, Gate.idle a₁, Gate.idle a₂]
    | 6 => [Gate.meas p l₁, Gate.meas a₁ l₂, Gate.idle a₂]
    | 7 => [Gate.prep p, Gate.prep a₁, Gate.ctrl {a₂} fun x =>
              onQubit a₂ (U * matZX (x l₁) (x l₂) * Uᴴ)]
    | 8 => [Gate.idle p, Gate.u2 a₁ a₂ matSWAP]
    | 9 => [Gate.u2 p a₁ matSWAP, Gate.idle a₂]
    | _ => []
  | two _ q₁ q₂ U b₁ b₂ b₃ b₄ l₁ l₂ l₃ l₄, s =>
    let p₁ := ι q₁
    let p₂ := ι q₂
    match s with
    | 0 => [Gate.idle p₁, Gate.prep b₁, Gate.prep b₂, Gate.prep b₃, Gate.prep b₄, Gate.idle p₂]
    | 1 => [Gate.idle p₁, Gate.u1 b₁ matH, Gate.idle b₂, Gate.idle b₃, Gate.u1 b₄ matH,
            Gate.idle p₂]
    | 2 => [Gate.idle p₁, Gate.u2 b₁ b₂ matCNOT, Gate.u2 b₄ b₃ matCNOT, Gate.idle p₂]
    | 3 => [Gate.idle p₁, Gate.idle b₁, Gate.u2 b₂ b₃ U, Gate.idle b₄, Gate.idle p₂]
    | 4 => [Gate.u2 p₁ b₁ matCNOT, Gate.idle b₂, Gate.idle b₃, Gate.u2 p₂ b₄ matCNOT]
    | 5 => [Gate.u1 p₁ matH, Gate.idle b₁, Gate.idle b₂, Gate.idle b₃, Gate.idle b₄,
            Gate.u1 p₂ matH]
    | 6 => [Gate.meas p₁ l₁, Gate.meas b₁ l₂, Gate.idle b₂, Gate.idle b₃, Gate.meas b₄ l₃,
            Gate.meas p₂ l₄]
    | 7 => [Gate.prep p₁, Gate.prep b₁,
            Gate.ctrl {b₂, b₃} (fun x => onPair b₂ b₃
              (U * Matrix.kroneckerMap (· * ·) (matZX (x l₁) (x l₂)) (matZX (x l₄) (x l₃)) * Uᴴ)),
            Gate.prep b₄, Gate.prep p₂]
    | 8 => [Gate.idle p₁, Gate.u2 b₁ b₂ matSWAP, Gate.u2 b₃ b₄ matSWAP, Gate.idle p₂]
    | 9 => [Gate.u2 p₁ b₁ matSWAP, Gate.idle b₂, Gate.idle b₃, Gate.u2 b₄ p₂ matSWAP]
    | _ => []

end TeleSite

/-- `C̃` (on the qubits `W ⊇ ι(V)`) is obtained from `C` by replacing the subcircuits `C ∩ R_j` of
the pairwise disjoint `C`-rectangles `R_j` by the teleportation circuits `C_tele(C_j)` (Lemma
7.1.1, Fig. 25b): `C̃` is well formed and has the depth of `C`; in the region of each site its
layers are those of `C_tele(C_j)`; elsewhere it applies the gates of `C` on `ι(V)` and identities
on all other qubits. -/
def IsTeleSubstitution (C : Circuit V) (C' : Circuit W) (ι : V ↪ W) {m : ℕ}
    (S : Fin m → TeleSite V W) : Prop :=
  C'.WellFormed ∧ C'.depth = C.depth ∧
    (∀ j, (S j).IsCRectIn C ∧ (S j).AuxValid ι) ∧
    PairwiseDisjointRects (fun j => (S j).rect) ∧
    (∀ i j, i ≠ j → Disjoint (S i).aux (S j).aux) ∧
    (∀ j s, s < 10 →
      ((C'.layerAt ((S j).t + s)).filter fun g => decide (g.support ⊆ (S j).qubits ι)).Perm
        ((S j).teleLayer ι s)) ∧
    (∀ s, s < C.depth → ∀ v, (∀ j, ¬ (S j).Covers ι s (ι v)) →
      C'.gateAt s (ι v) = (C.gateAt s v).map (Gate.map ι)) ∧
    ∀ s, s < C.depth → ∀ w, (∀ v, ι v ≠ w) → (∀ j, ¬ (S j).Covers ι s w) →
      C'.gateAt s w = some (Gate.idle w)

end FTOneShotEnt


