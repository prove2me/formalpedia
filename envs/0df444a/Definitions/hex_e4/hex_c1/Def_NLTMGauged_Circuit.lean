-- Prove2me | Definitions.hex_e4.hex_c1.Def_NLTMGauged_Circuit
-- name    : NLTMGauged_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:52.698227+00:00
-- url     : https://prove2.me/theorems/e4c125b3-8a87-54e1-a97b-9c7cd7e4eac0
-- title:
--   Circuits of two-qudit gates, depth, backward light cones, partial trace and magic circuit complexity (Definition 2)
-- statement:
--   1. A **gate** is an arbitrary unitary on the tensor factor of a set of at most two sites (local dimensions are fixed). A **layer** is a list of gates with pairwise disjoint supports; a **circuit** is a list of layers applied first to last; its **depth** is the number of layers. The backward **light cone** of a set $R$ of output sites adjoins, from the last layer to the first, the support of every gate meeting the current set.
--   2. `reducedState keep φ` is $\mathrm{Tr}_A|\varphi\rangle\langle\varphi|$ where the kept sites $\mathrm{keep}(i)$ are qubits labelled by an output index set $Q$ and $A$ is the set of all other sites.
--   3. A **branch** of Eq. (3) at local dimension bound $d_{\max}$: a qudit system $\{0,\dots,M-1\}$ with dimensions $2\le d_v\le d_{\max}$, a pure qudit stabilizer state $|S\rangle$, a circuit $V$, and designated qubit sites kept; its output is $\mathrm{Tr}_A(V|S\rangle\langle S|V^\dagger)$. A **preparation** is a convex combination $\sum_{j=1}^r p_j(\cdot)$ of $r\ge1$ branches with $p_j>0$, $\sum_jp_j=1$; its depth is $\max_j\mathrm{depth}(V_j)$.
--   4. $\mathscr C^{(d_{\max})}_{\rm magic}(\rho)=\min$ over preparations of $\rho$ of $\max_j\mathrm{depth}(V_j)$ (Eq. (4)). The predicates `MagicDepthGT dmax ρ b`, `MagicDepthGE dmax ρ b` and `MagicDepthLE dmax ρ D` say: every preparation of $\rho$ has depth $>b$; every preparation has depth $\ge b$; some preparation has depth $\le D$. These are exactly $\mathscr C>b$, $\mathscr C\ge b$, $\mathscr C\le D$.
--
--   **Formalization Note** No infimum over a possibly empty set is taken: a lower bound on $\mathscr C$ is the statement about every preparation. The input size, dimensions, stabilizer state, circuit and retained qubits vary between branches.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Section 2.1 and Definition 2, p. 4; Fig. 1 caption, p. 3

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

/-!
# Circuits, light cones and magic circuit complexity (Definition 2)

arXiv:2609.40220v1, Section 2.1 and Definition 2, pp. 3-4 (PDF 5-6); Fig. 1 caption, PDF 5.

* A gate is an arbitrary unitary on the tensor factor of a set of at most two sites (local
  dimensions are fixed). A layer is a list of gates with pairwise disjoint supports; a circuit is a
  list of layers, applied first to last, and its depth is the number of layers.
* The backward light cone of a set `R` of output sites adjoins, layer by layer from the last one,
  the support of every gate that meets the current set.
* `reducedState keep φ` is `Tr_A |φ⟩⟨φ|` for the sites `A` outside the range of `keep`; the kept
  sites are qubits labelled by the output index type `Q`.
* A *branch* of Definition 2 at dimension bound `dmax`: a finite qudit system `Fin M` with local
  dimensions in `[2, dmax]`, a pure qudit stabilizer state, a circuit, and `|Q|` designated qubit
  sites kept. A *preparation* is a convex combination (`r ≥ 1` branches, weights `p_j > 0`
  summing to `1`); its depth is `max_j depth(V_j)`.
* `C^{(dmax)}_magic(ρ) = min over preparations of max_j depth(V_j)` (Eq. (4)). Statements
  `C_magic(ρ) > b`, `C_magic(ρ) ≥ b` and `C_magic(ρ) ≤ D` are expressed as `MagicDepthGT`,
  `MagicDepthGE` (every preparation of `ρ` has depth `> b`, resp. `≥ b`) and `MagicDepthLE`
  (some preparation of `ρ` has depth `≤ D`); no infimum over a possibly empty set is taken.
-/

open Matrix

namespace NLTMGauged

/-- A gate: an arbitrary unitary acting on the tensor factor of a set of at most two sites. -/
structure Gate {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) where
  /-- The sites the gate acts on. -/
  supp : Finset V
  card_supp : supp.card ≤ 2
  /-- The unitary on `⊗_{v ∈ supp} ℂ^{d v}`. -/
  U : Matrix (∀ v : supp, Fin (d v)) (∀ v : supp, Fin (d v)) ℂ
  unitary : U ∈ Matrix.unitaryGroup (∀ v : supp, Fin (d v)) ℂ

/-- The operator `U ⊗ I` of a gate on the whole system. -/
def Gate.op {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (g : Gate d) : Op d :=
  embedOp g.supp g.U

/-- A layer: gates with pairwise disjoint supports. -/
structure Layer {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) where
  gates : List (Gate d)
  disjoint : gates.Pairwise fun g h => Disjoint g.supp h.supp

/-- The unitary of a layer (the order of its commuting gates is immaterial). -/
def Layer.op {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (L : Layer d) : Op d :=
  (L.gates.map Gate.op).prod

/-- A circuit: a list of layers, the head applied first. -/
abbrev Circuit {V : Type} [Fintype V] [DecidableEq V] (d : V → ℕ) := List (Layer d)

/-- The depth of a circuit: its number of layers. -/
def Circuit.depth {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (c : Circuit d) : ℕ :=
  List.length c

/-- The unitary `L_D ⋯ L_1` of the circuit `[L_1, …, L_D]`. -/
def Circuit.op {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (c : Circuit d) : Op d :=
  ((List.map Layer.op c).reverse).prod

/-- One backward step of the light cone through a layer: adjoin the supports of the gates of the
layer that meet `S`. -/
def Layer.coneStep {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (L : Layer d)
    (S : Finset V) : Finset V :=
  L.gates.foldr (fun g acc => if (g.supp ∩ S).Nonempty then g.supp ∪ acc else acc) S

/-- The backward light cone of the output sites `R` under the circuit (last layer first). -/
def Circuit.lightCone {V : Type} [Fintype V] [DecidableEq V] {d : V → ℕ} (c : Circuit d)
    (R : Finset V) : Finset V :=
  List.foldr (fun L S => Layer.coneStep L S) R c

open scoped Classical in
/-- `Tr_A |φ⟩⟨φ|`: the reduced state of `φ` on the qubit sites `keep i` (labelled by `Q`),
all other sites `A` being traced out. -/
noncomputable def reducedState {Q V : Type} [Fintype Q] [Fintype V] [DecidableEq V]
    {d : V → ℕ} (keep : Q ↪ V) (φ : Config d → ℂ) : Matrix (Q → Fin 2) (Q → Fin 2) ℂ :=
  Matrix.of fun x y => ∑ c : Config d, ∑ c' : Config d,
    if (∀ i, ((c (keep i) : ℕ)) = (x i : ℕ)) ∧ (∀ i, ((c' (keep i) : ℕ)) = (y i : ℕ)) ∧
        (∀ v, v ∉ Set.range keep → c v = c' v) then φ c * star (φ c') else 0

/-- One branch of Eq. (3) at local dimension bound `dmax`, with designated output qubits `Q`. -/
structure Branch (Q : Type) [Fintype Q] (dmax : ℕ) where
  /-- Number of input qudits. -/
  M : ℕ
  /-- Local dimensions. -/
  d : Fin M → ℕ
  dim_ge : ∀ v, 2 ≤ d v
  dim_le : ∀ v, d v ≤ dmax
  /-- The pure qudit stabilizer input `|S_j⟩`. -/
  ψ : Config d → ℂ
  stab : IsStabilizerState ψ
  /-- The circuit `V_j`. -/
  V : Circuit d
  /-- The designated qubits that are kept. -/
  keep : Q ↪ Fin M
  keep_qubit : ∀ i, d (keep i) = 2

/-- The output `Tr_{A_j}(V_j |S_j⟩⟨S_j| V_j†)` of a branch. -/
noncomputable def Branch.state {Q : Type} [Fintype Q] {dmax : ℕ} (b : Branch Q dmax) :
    Matrix (Q → Fin 2) (Q → Fin 2) ℂ :=
  reducedState b.keep (b.V.op *ᵥ b.ψ)

/-- A preparation (Eq. (3)) at local dimension bound `dmax`: `r ≥ 1` branches with weights
`p_j > 0` summing to one. -/
structure Preparation (Q : Type) [Fintype Q] (dmax : ℕ) where
  r : ℕ
  r_pos : 1 ≤ r
  p : Fin r → ℝ
  p_pos : ∀ j, 0 < p j
  p_sum : ∑ j, p j = 1
  branch : Fin r → Branch Q dmax

/-- The prepared state `Σ_j p_j Tr_{A_j}(V_j |S_j⟩⟨S_j| V_j†)`. -/
noncomputable def Preparation.state {Q : Type} [Fintype Q] {dmax : ℕ} (P : Preparation Q dmax) :
    Matrix (Q → Fin 2) (Q → Fin 2) ℂ :=
  ∑ j, ((P.p j : ℝ) : ℂ) • (P.branch j).state

/-- The depth `max_j depth(V_j)` of a preparation. -/
def Preparation.depth {Q : Type} [Fintype Q] {dmax : ℕ} (P : Preparation Q dmax) : ℕ :=
  Finset.univ.sup fun j => (P.branch j).V.depth

/-- `C^{(dmax)}_magic(ρ) > b`: every preparation of `ρ` at bound `dmax` has depth `> b`. -/
def MagicDepthGT {Q : Type} [Fintype Q] (dmax : ℕ) (ρ : Matrix (Q → Fin 2) (Q → Fin 2) ℂ)
    (b : ℝ) : Prop :=
  ∀ P : Preparation Q dmax, P.state = ρ → b < (P.depth : ℝ)

/-- `C^{(dmax)}_magic(ρ) ≥ b`: every preparation of `ρ` at bound `dmax` has depth `≥ b`. -/
def MagicDepthGE {Q : Type} [Fintype Q] (dmax : ℕ) (ρ : Matrix (Q → Fin 2) (Q → Fin 2) ℂ)
    (b : ℝ) : Prop :=
  ∀ P : Preparation Q dmax, P.state = ρ → b ≤ (P.depth : ℝ)

/-- `C^{(dmax)}_magic(ρ) ≤ D`: some preparation of `ρ` at bound `dmax` has depth `≤ D`. -/
def MagicDepthLE {Q : Type} [Fintype Q] (dmax : ℕ) (ρ : Matrix (Q → Fin 2) (Q → Fin 2) ℂ)
    (D : ℕ) : Prop :=
  ∃ P : Preparation Q dmax, P.state = ρ ∧ P.depth ≤ D

end NLTMGauged


