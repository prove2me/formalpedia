-- Prove2me | Definitions.hex_cf.hex_ce.Def_IntrinsicCutCost_Network
-- name    : IntrinsicCutCost_Network
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:07.953372+00:00
-- url     : https://prove2.me/theorems/cfcee4fc-727e-5145-9257-ba87b96e7cd4
-- title:
--   Protocols with free local processing between parties (bipartite and tree networks)
-- statement:
--   This formalizes Definition 3.7 and the tree model of Proposition 4.2. The data qubits are partitioned among finitely many parties ($\mathrm{own}:Q\to P$). A protocol may use any finite number of local ancillas at each party (unlimited local memory). All ancillas start in $|0\rangle$ except that designated pairs of ancillas held by two different parties start in the Bell state $(|00\rangle+|11\rangle)/\sqrt2$ (the supplied shared pairs; the resource is independent of the input). A layer may contain arbitrary finite-outcome instruments on qubits of a single party (free local processing) and counted two-qubit instruments on qubits of two parties (crossing operations), possibly restricted to specified links between ancillas; classical communication, randomness and processing are free (adaptive tree). The output data are read at the original data qubits. Exactness, trajectories and the trajectory operators $K_\beta$ are as for hardware circuits.
--
--   In the bipartite case Alice holds $U$ and Bob holds $U^c$; $\nu$ is the maximum matching size of the bipartite link set. For a tree $T$ on the parties, $U_e$ is the data on one side of the edge $e$, and $b_e$ counts the Bell pairs supplied across $e$.
--
--   These models are the setting of Theorem 3.8 and Propositions 4.1-4.2, where only the crossing resource is charged.
--
--   **Formalization Note** "No crossing operation" is the link restriction `some ∅`; unrestricted crossing operations (Theorem 3.8, parts 2-3) are `none`. $\chi_{U_e}$ is symmetric in $U_e\leftrightarrow U_e^c$, so the side of $e$ used for $U_e$ is immaterial.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Definition 3.7, p. 17; Proposition 4.2, pp. 22-23

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit

/-!
Protocols with free local processing among several parties (Chu, arXiv:2609.39705v2,
Definition 3.7, p. 17, for two parties; Proposition 4.2, pp. 22-23, for the vertices of a tree).

Each data qubit is owned by a party (`own : D → P`).  A protocol chooses any finite number of
local ancilla qubits for every party (unlimited local memory).  Every ancilla starts in `|0⟩`,
except that `nBell` designated pairs of ancillas, each pair held by two different parties, start
in the Bell state `(|00⟩ + |11⟩)/√2` (the supplied shared entanglement).  A layer may contain
arbitrary finite-outcome instruments on any qubits of one party (free local processing) and
two-qubit instruments on two qubits of different parties (counted crossing operations); when
`links = some Lk`, crossing operations are allowed only on the linked ancilla pairs of `Lk`
(`some ∅` forbids crossing operations).  Classical communication, randomness and processing are
free (adaptive tree).  The output data are read at the original data qubits of their owners.
-/

noncomputable section

namespace IntrinsicCutCost

open Matrix

variable {D P : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]

/-- The ancilla qubits of the parties: `anc p` qubits at party `p`. -/
abbrev NAnc (P : Type) (anc : P → ℕ) := Σ p : P, Fin (anc p)

/-- All qubits of a protocol: the data qubits and the ancillas. -/
abbrev NQ (D P : Type) (anc : P → ℕ) := D ⊕ NAnc P anc

/-- The owner of a qubit. -/
def nOwner (own : D → P) {anc : P → ℕ} : NQ D P anc → P
  | Sum.inl q => own q
  | Sum.inr a => a.1

/-- A primitive crosses between parties: it acts on qubits of two different parties. -/
def NCrossing (own : D → P) {anc : P → ℕ} (p : QOp (NQ D P anc)) : Prop :=
  ∃ x ∈ p.sites, ∃ y ∈ p.sites, nOwner own x ≠ nOwner own y

/-- Allowed primitives: any instrument on qubits of one party, or a two-qubit instrument on
qubits of two parties (restricted to linked ancilla pairs when `links = some Lk`; links are
given by party and ancilla index). -/
def NetOk (own : D → P) (anc : P → ℕ) (links : Option (Set ((Σ _ : P, ℕ) × (Σ _ : P, ℕ))))
    (p : QOp (NQ D P anc)) : Prop :=
  (∃ π : P, ∀ x ∈ p.sites, nOwner own x = π) ∨
  (p.sites.card = 2 ∧ NCrossing own p ∧
    match links with
    | none => True
    | some Lk => ∃ a b : NAnc P anc, ((⟨a.1, a.2.val⟩, ⟨b.1, b.2.val⟩) ∈ Lk) ∧
        p.sites = {Sum.inr a, Sum.inr b})

/-- A protocol with free local processing among the parties `P` (Definition 3.7 for two
parties; the tree model of Proposition 4.2). -/
structure NetProtocol (own : D → P) (links : Option (Set ((Σ _ : P, ℕ) × (Σ _ : P, ℕ))))
    (R : Type) where
  /-- Number of local ancilla qubits of each party. -/
  anc : P → ℕ
  /-- Number of supplied Bell pairs. -/
  nBell : ℕ
  /-- The two ancillas holding each Bell pair. -/
  bell : Fin nBell → NAnc P anc × NAnc P anc
  /-- All Bell-pair qubits are distinct. -/
  bell_inj : Function.Injective fun x : Fin nBell × Bool =>
    if x.2 then (bell x.1).1 else (bell x.1).2
  /-- Each Bell pair is shared between two different parties. -/
  bell_cross : ∀ j, (bell j).1.1 ≠ (bell j).2.1
  /-- The adaptive protocol. -/
  tree : GTree (NQ D P anc) (NetOk own anc links) R

namespace NetProtocol

variable {own : D → P} {links : Option (Set ((Σ _ : P, ℕ) × (Σ _ : P, ℕ)))} {R : Type}

/-- Amplitude of the initial ancilla state: Bell pairs on the designated pairs and `|0⟩` on
every other ancilla. -/
def initAmp (π : NetProtocol own links R) (a : NAnc P π.anc → Fin 2) : ℂ := by
  classical
  exact (∏ j, (if a (π.bell j).1 = a (π.bell j).2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)) *
    ∏ w : NAnc P π.anc,
      (if (∃ j, (π.bell j).1 = w ∨ (π.bell j).2 = w) then 1 else (if a w = 0 then 1 else 0))

/-- Complete trajectories: a trajectory of the tree and the final bra on every ancilla. -/
abbrev FTraj (π : NetProtocol own links R) := π.tree.Traj × (NAnc P π.anc → Fin 2)

/-- The trajectory operator from the input data to the output data. -/
def K (π : NetProtocol own links R) (β : π.FTraj) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => ∑ a : NAnc P π.anc → Fin 2,
    π.tree.op β.1 (Sum.elim x β.2) (Sum.elim y a) * π.initAmp a

/-- The reported label. -/
def report (π : NetProtocol own links R) (β : π.FTraj) : R := π.tree.report β.1

/-- Exact extraction of the syndrome of the check list `C`. -/
def IsExact (C : PauliList D) (π : NetProtocol own links (Fin C.r → ZMod 2)) : Prop :=
  ∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ),
    ∑ β ∈ Finset.univ.filter (fun β => π.report β = s), π.K β * ρ * (π.K β)ᴴ =
      C.proj s * ρ * C.proj s

/-- Number of crossing operations on a trajectory. -/
def crossCount (π : NetProtocol own links R) (β : π.FTraj) : ℕ :=
  π.tree.countWith (NCrossing own) β.1

/-- Number of layers containing a crossing operation on a trajectory. -/
def crossLayers (π : NetProtocol own links R) (β : π.FTraj) : ℕ :=
  π.tree.layersWith (NCrossing own) β.1

/-- Every crossing operation of the protocol satisfies `Q`. -/
def AllCross (π : NetProtocol own links R) (Q : QOp (NQ D P π.anc) → Prop) : Prop :=
  π.tree.AllPrims fun p => NCrossing own p → Q p

/-- The protocol uses no crossing operation. -/
def NoCross (π : NetProtocol own links R) : Prop := π.AllCross fun _ => False

end NetProtocol

/-- Bipartite setting (Definition 3.7): Alice (`true`) owns the data in `U`, Bob (`false`) the
rest. -/
def bipOwn (U : Finset D) (q : D) : Bool := decide (q ∈ U)

/-- Bipartite crossing links: Alice's ancilla `i` may interact with Bob's ancilla `j` exactly
when `(i, j) ∈ Lk`. -/
def bipLinks (Lk : Finset (ℕ × ℕ)) : Set ((Σ _ : Bool, ℕ) × (Σ _ : Bool, ℕ)) :=
  {x | x.1.1 = true ∧ x.2.1 = false ∧ (x.1.2, x.2.2) ∈ Lk}

/-- The maximum matching size `ν` of a bipartite link set. -/
def linkMatching (Lk : Finset (ℕ × ℕ)) : ℕ :=
  (Lk.powerset.filter fun M => (M.image Prod.fst).card = M.card ∧
    (M.image Prod.snd).card = M.card).sup Finset.card

/-- The data on one side of the tree edge `e`: the data owned by vertices in the component of
`e`'s first endpoint after deleting `e` (Proposition 4.2, `U_e`). -/
def sideData (T : SimpleGraph P) (own : D → P) (e : Sym2 P) : Set D :=
  {q | (T.deleteEdges {e}).Reachable (Quot.out e).1 (own q)}

/-- Number of supplied Bell pairs whose two holders are the endpoints of `e`. -/
def NetProtocol.bellOn {own : D → P} {links : Option (Set ((Σ _ : P, ℕ) × (Σ _ : P, ℕ)))}
    {R : Type} (π : NetProtocol own links R) (e : Sym2 P) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => s((π.bell j).1.1, (π.bell j).2.1) = e).card

end IntrinsicCutCost

end


