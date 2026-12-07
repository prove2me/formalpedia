-- Prove2me | Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
-- name    : IntrinsicCutCost_Circuit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:11.0405+00:00
-- url     : https://prove2.me/theorems/60711169-a15c-5477-8d6c-67e7bd501b39
-- title:
--   Adaptive hardware-local extraction circuits, complete Kraus trajectories, depth, crossing counts, κ
-- statement:
--   This is Definition 2.2 of the paper. A **hardware graph** $G_{hw}=(V_{hw},E_{hw})$ has data sites $Q\subseteq V_{hw}$ (here an injective placement of the data labels); for a region $L\subseteq V_{hw}$ the data subset is $U=Q\cap L$ and the **edge boundary** is $\partial L=\{uv\in E_{hw}:u\in L,\ v\notin L\}$ (eq. (2.2)).
--
--   A **primitive** is a finite-outcome instrument on one vertex or on the two endpoints of a hardware edge, given by Kraus operators $K_{o,\alpha}$ (observed outcome $o$, unobserved refinement index $\alpha$) with $\sum_{o,\alpha}K_{o,\alpha}^\dagger K_{o,\alpha}=I$. A layer is a set of primitives with disjoint supports. An **adaptive circuit** is a finite tree: each internal node is a layer, whose observed outcomes select the next subcircuit, or a free classical coin; each leaf carries the reported label. Every vertex holds one qubit; the data qubit $q$ starts and ends at its site; every other vertex holds an ancilla starting in a product state uncorrelated with the data, and every ancilla is discarded at the end.
--
--   A **complete Kraus trajectory** $\beta$ fixes the path, all refinement indices and coin outcomes, a term of each ancilla's initial state, and a computational-basis bra on each ancilla at the end; it gives one operator $K_\beta$ from the input data space to the output data space. The circuit is **exact** for a check list when
--
--   $$
--   \sum_{\beta:\,m(\beta)=s}K_\beta\,\rho\,K_\beta^\dagger=\Pi_s\rho\,\Pi_s\quad\text{for every syndrome }s\text{ and every operator }\rho .
--   $$
--
--   $\operatorname{depth}(C)$ is the largest number of quantum layers on a nonzero trajectory, and $g_L(\beta)$ counts the two-qubit operations of $\beta$ on edges of $\partial L$. Finally
--
--   $$
--   \kappa(S,G_{hw})=\max_{L:\ |\partial L|>0}\frac{\chi_{Q\cap L}(S)}{|\partial L|}\qquad(\text{eq. }(3.5)),
--   $$
--
--   with the empty maximum $0$. The module also defines primitive classes (CNOT, CZ, Pauli measurement, unitary, Clifford unitary, preparation of $|0\rangle$/$|+\rangle$), the largest matching $\nu_L$ of boundary edges, the worst-case number of layers containing a given kind of primitive, $T_2(C)$ (eq. before (F.1)), and exactness up to a recorded Pauli frame (Proposition A.2).
--
--   This model is the domain of the goal theorem and of every lower bound of the mission.
--
--   **Formalization Note** The tree, layers and primitives are generic in the set of qubit locations and in the predicate selecting allowed primitives, so the same model also serves the protocols with free local processing. Kraus operators of the trajectory are composed in the order of the layers and contracted with the product ancilla input and the final local bras, so $g_L(\beta)$ counts the actual crossing primitives of $\beta$. Mixed product ancillas are given by finite decompositions $\rho_w=\sum_k|\varphi_{w,k}\rangle\langle\varphi_{w,k}|$.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Definition 2.1 and Definition 2.2, pp. 12-13; eq. (3.5) and g_L, p. 16; Remark 3.6 (ν_L), p. 17; Appendix A.3, pp. 36-37; T_2, p. 65

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

/-!
Adaptive layered circuits of finite-outcome instruments and their complete Kraus trajectories
(Chu, arXiv:2609.39705v2, Definition 2.2, pp. 12-13; Appendix A.3, pp. 36-37).

The circuit model is generic in the set `X` of qubit locations and in a predicate `ok` saying
which primitives a layer may contain.  It is specialised to
* hardware circuits (`HwCircuit`, Definition 2.2): `X` is the vertex set of a hardware graph,
  every vertex holds one qubit, primitives act on one vertex or on the two endpoints of a
  hardware edge, data start and end at fixed sites, ancillas start in product states;
* network protocols with free local processing (Definition 3.7, Proposition 4.2) in
  `Def_IntrinsicCutCost_Network`.

A primitive is a finite-outcome instrument given by a Kraus refinement
`K_{o,α}` (outcome `o`, unobserved refinement index `α`) with `∑_{o,α} K†K = I`.
A circuit is a finite tree: a node is either the end (with the reported label), a layer of
disjoint primitives whose observed outcomes select the child, or a free classical coin.
Later choices depend only on observed outcomes, never on refinement indices.  A complete
trajectory fixes the path, every refinement index, every coin outcome, the initial
decomposition index of each product ancilla and the final computational-basis bra contracting
each ancilla; it gives one operator `K_β` from the input data space to the output data space.
-/

noncomputable section

namespace IntrinsicCutCost

open Matrix

/-! ### Primitives and layers -/

/-- A finite-outcome instrument on the qubits at the locations `sites`, given by a Kraus
refinement `kraus o α` (outcome `o`, refinement index `α`), trace preserving. -/
structure QOp (X : Type) [DecidableEq X] where
  /-- The locations acted on. -/
  sites : Finset X
  /-- Number of observed outcomes. -/
  nOut : ℕ
  /-- Number of (unobserved) Kraus refinement indices per outcome. -/
  nKr : ℕ
  /-- Kraus operators. -/
  kraus : Fin nOut → Fin nKr → Matrix (↥sites → Fin 2) (↥sites → Fin 2) ℂ
  /-- Trace preservation `∑_{o,α} K_{o,α}† K_{o,α} = I`. -/
  tp : ∑ o, ∑ a, (kraus o a)ᴴ * kraus o a = 1

namespace QOp

variable {X : Type} [DecidableEq X]

/-- The primitive crosses the cut `L | Lᶜ`: it acts on a location in `L` and one outside. -/
def Crosses (p : QOp X) (L : Finset X) : Prop :=
  ∃ u ∈ p.sites, ∃ v ∈ p.sites, u ∈ L ∧ v ∉ L

/-- A two-qubit primitive. -/
def IsTwoQubit (p : QOp X) : Prop := p.sites.card = 2

/-- The CNOT gate with control `c` and target `t` on a two-location register. -/
def cnotOn {S : Finset X} (c t : ↥S) : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
  fun x y => if (∀ w, w ≠ t → x w = y w) ∧ x t = y t + y c then 1 else 0

/-- The CZ gate on two locations `u ≠ v` of a register. -/
def czOn {S : Finset X} (u v : ↥S) : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ :=
  fun x y => if x = y then (if x u = 1 ∧ x v = 1 then -1 else 1) else 0

/-- Every Kraus operator of `p` is a scalar multiple of the matrix `M`. -/
def KrausProp (p : QOp X) (M : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ) : Prop :=
  ∀ o a, ∃ z : ℂ, p.kraus o a = z • M

/-- A crossing CNOT: a two-qubit primitive each of whose Kraus operators is a multiple of a
CNOT gate (either orientation). -/
def IsCNOT (p : QOp X) : Prop :=
  p.IsTwoQubit ∧ ∃ c t : ↥p.sites, c ≠ t ∧ p.KrausProp (cnotOn c t)

/-- A CZ gate (up to the scalars of a Kraus refinement). -/
def IsCZ (p : QOp X) : Prop :=
  p.IsTwoQubit ∧ ∃ u v : ↥p.sites, u ≠ v ∧ p.KrausProp (czOn u v)

/-- A projective measurement of one Pauli operator `P(w)` on the sites of `p`: every Kraus
operator of outcome `o` is a multiple of `(I + (−1)^{b(o)} P(w))/2`. -/
def IsPauliMeas (p : QOp X) : Prop :=
  ∃ (w : BinVec ↥p.sites) (b : Fin p.nOut → ZMod 2), ∀ o a, ∃ z : ℂ,
    p.kraus o a = z • ((1 / 2 : ℂ) • (1 + (if b o = 1 then (-1 : ℂ) else 1) • pauliOp w))

/-- A unitary primitive: every Kraus operator is a multiple of one fixed unitary. -/
def IsUnitary (p : QOp X) : Prop :=
  ∃ W : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ,
    W ∈ Matrix.unitaryGroup (↥p.sites → Fin 2) ℂ ∧ p.KrausProp W

/-- A Clifford unitary primitive: unitary, and conjugation maps Pauli operators to Pauli
operators up to phase. -/
def IsCliffordUnitary (p : QOp X) : Prop :=
  ∃ W : Matrix (↥p.sites → Fin 2) (↥p.sites → Fin 2) ℂ,
    W ∈ Matrix.unitaryGroup (↥p.sites → Fin 2) ℂ ∧ p.KrausProp W ∧
    ∀ v : BinVec ↥p.sites, ∃ (w : BinVec ↥p.sites) (z : ℂ), W * pauliOp v * Wᴴ = z • pauliOp w

/-- The one-qubit states `|0⟩` and `|+⟩`. -/
def ket0 : Fin 2 → ℂ := fun b => if b = 0 then 1 else 0
/-- The state `|+⟩`. -/
def ketPlus : Fin 2 → ℂ := fun _ => ((Real.sqrt 2)⁻¹ : ℝ)

/-- A one-qubit preparation (reset) into `|0⟩` or `|+⟩`: every Kraus operator has the form
`|φ⟩⟨w|` with `φ ∈ {|0⟩, |+⟩}` fixed. -/
def IsPrep (p : QOp X) : Prop :=
  p.sites.card = 1 ∧ ∃ (s0 : ↥p.sites) (φ : Fin 2 → ℂ), (φ = ket0 ∨ φ = ketPlus) ∧
    ∀ o a, ∃ w : (↥p.sites → Fin 2) → ℂ, p.kraus o a = fun x y => φ (x s0) * star (w y)

/-- The rank-two class of Remark 3.6 and Proposition F.1: a CNOT, a CZ, or an individual
projective measurement of one two-qubit Pauli operator. -/
def IsRankTwo (p : QOp X) : Prop := p.IsCNOT ∨ p.IsCZ ∨ (p.IsTwoQubit ∧ p.IsPauliMeas)

end QOp

/-- A layer: finitely many primitives, each allowed by `ok`, with pairwise disjoint sites. -/
structure GLayer (X : Type) [DecidableEq X] (ok : QOp X → Prop) where
  /-- Number of primitives. -/
  m : ℕ
  /-- The primitives. -/
  prim : Fin m → QOp X
  /-- Each primitive is allowed. -/
  prim_ok : ∀ i, ok (prim i)
  /-- Disjoint supports. -/
  disj : ∀ i j, i ≠ j → Disjoint (prim i).sites (prim j).sites

namespace GLayer

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop}

/-- Observed outcome of a layer: one outcome per primitive. -/
abbrev Out (L : GLayer X ok) := (i : Fin L.m) → Fin (L.prim i).nOut

/-- Refinement indices of a layer: one per primitive. -/
abbrev KIdx (L : GLayer X ok) := (i : Fin L.m) → Fin (L.prim i).nKr

/-- The Kraus operator of a layer on the whole register for an outcome and refinement. -/
def op (L : GLayer X ok) (o : L.Out) (a : L.KIdx) : Matrix (X → Fin 2) (X → Fin 2) ℂ :=
  (List.ofFn fun i => embedOp (L.prim i).sites ((L.prim i).kraus (o i) (a i))).prod

end GLayer

/-- An adaptive circuit: a finite tree whose internal nodes are quantum layers (the observed
outcome selects the child) or free classical coins, and whose leaves carry the reported
label. -/
inductive GTree (X : Type) [DecidableEq X] (ok : QOp X → Prop) (R : Type) : Type
  /-- End of the circuit with reported label `rep`. -/
  | stop (rep : R) : GTree X ok R
  /-- A quantum layer; the next subcircuit depends on the observed outcome. -/
  | step (L : GLayer X ok) (next : L.Out → GTree X ok R) : GTree X ok R
  /-- Free classical randomness: outcome `i` with probability `p i`. -/
  | coin (n : ℕ) (p : Fin n → ℝ) (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)
      (next : Fin n → GTree X ok R) : GTree X ok R

namespace GTree

variable {X : Type} [DecidableEq X] [Fintype X] {ok : QOp X → Prop} {R : Type}

/-- Trajectories through the tree: the observed outcomes, all refinement indices and coin
outcomes along a root-to-leaf path. -/
def Traj : GTree X ok R → Type
  | stop _ => Unit
  | step L next => Σ o : L.Out, L.KIdx × Traj (next o)
  | coin n _ _ next => Σ i : Fin n, Traj (next i)

instance instFintypeTraj : (t : GTree X ok R) → Fintype t.Traj
  | stop _ => inferInstanceAs (Fintype Unit)
  | step L next => by
      letI := fun o => instFintypeTraj (next o)
      exact inferInstanceAs (Fintype (Σ o : L.Out, L.KIdx × Traj (next o)))
  | coin n _ _ next => by
      letI := fun i => instFintypeTraj (next i)
      exact inferInstanceAs (Fintype (Σ i : Fin n, Traj (next i)))

/-- The operator applied along a trajectory on the whole register (later layers on the left;
a coin outcome contributes the scalar `√p`). -/
def op : (t : GTree X ok R) → t.Traj → Matrix (X → Fin 2) (X → Fin 2) ℂ
  | stop _, _ => 1
  | step L next, ⟨o, a, β⟩ => op (next o) β * L.op o a
  | coin _ p _ next, ⟨i, β⟩ => ((Real.sqrt (p i) : ℝ) : ℂ) • op (next i) β

/-- The reported label of a trajectory. -/
def report : (t : GTree X ok R) → t.Traj → R
  | stop r, _ => r
  | step _ next, ⟨o, _, β⟩ => report (next o) β
  | coin _ _ _ next, ⟨i, β⟩ => report (next i) β

/-- Number of quantum layers (layers with at least one primitive) on a trajectory. -/
def layers : (t : GTree X ok R) → t.Traj → ℕ
  | stop _, _ => 0
  | step L next, ⟨o, _, β⟩ => (if 0 < L.m then 1 else 0) + layers (next o) β
  | coin _ _ _ next, ⟨i, β⟩ => layers (next i) β

/-- Number of primitives satisfying `P` on a trajectory. -/
def countWith (P : QOp X → Prop) : (t : GTree X ok R) → t.Traj → ℕ
  | stop _, _ => 0
  | step L next, ⟨o, _, β⟩ => by
      classical
      exact (Finset.univ.filter fun i => P (L.prim i)).card + countWith P (next o) β
  | coin _ _ _ next, ⟨i, β⟩ => countWith P (next i) β

/-- Number of layers on a trajectory containing at least one primitive satisfying `P`. -/
def layersWith (P : QOp X → Prop) : (t : GTree X ok R) → t.Traj → ℕ
  | stop _, _ => 0
  | step L next, ⟨o, _, β⟩ => by
      classical
      exact (if ∃ i, P (L.prim i) then 1 else 0) + layersWith P (next o) β
  | coin _ _ _ next, ⟨i, β⟩ => layersWith P (next i) β

/-- Every primitive anywhere in the tree satisfies `P`. -/
def AllPrims (P : QOp X → Prop) : GTree X ok R → Prop
  | stop _ => True
  | step L next => (∀ i, P (L.prim i)) ∧ ∀ o, AllPrims P (next o)
  | coin _ _ _ next => ∀ i, AllPrims P (next i)

/-- The 0/1 measurement record of a trajectory: the outcomes of the two-outcome primitives
in the order they occur. -/
def outcomeBits : (t : GTree X ok R) → t.Traj → List (ZMod 2)
  | stop _, _ => []
  | step L next, ⟨o, _, β⟩ =>
      (List.ofFn fun i : Fin L.m =>
        if (L.prim i).nOut = 2 then [((o i : ℕ) : ZMod 2)] else []).flatten ++
        outcomeBits (next o) β
  | coin _ _ _ next, ⟨i, β⟩ => outcomeBits (next i) β

end GTree

/-! ### Hardware circuits (Definition 2.2) -/

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- The edge boundary `∂L = {uv ∈ E_hw : u ∈ L, v ∉ L}` (eq. (2.2), p. 12). -/
def edgeBoundary (G : SimpleGraph V) (L : Finset V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e => e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ L ∧ v ∉ L

/-- The data subset `U = Q ∩ L` of a hardware region, as data labels. -/
def dataIn (pos : D ↪ V) (L : Finset V) : Finset D := by
  classical
  exact Finset.univ.filter fun q => pos q ∈ L

/-- Hardware-local primitives: a one-qubit instrument at a vertex or a two-qubit instrument on
the endpoints of a hardware edge. -/
def HwLocal (G : SimpleGraph V) (p : QOp V) : Prop :=
  p.sites.card = 1 ∨ ∃ u v, G.Adj u v ∧ p.sites = {u, v}

/-- The non-data vertices (ancilla sites). -/
abbrev Anc (pos : D ↪ V) := {w : V // ∀ q, pos q ≠ w}

/-- The full configuration with data configuration `x` at the data sites and ancilla
configuration `a` elsewhere. -/
def fullCfg (pos : D ↪ V) (x : D → Fin 2) (a : Anc pos → Fin 2) : V → Fin 2 := fun w => by
  classical
  exact if h : ∃ q, pos q = w then x h.choose else a ⟨w, fun q hq => h ⟨q, hq⟩⟩

/-- An adaptive hardware-local circuit (Definition 2.2): every vertex of the hardware graph holds
one qubit; data qubit `q` starts and ends at the site `pos q`; every other vertex holds an
ancilla that starts in a product state (the mixed state `∑_k |φ_{w,k}⟩⟨φ_{w,k}|`, given by the
decomposition vectors `ancVec w k`), uncorrelated with the data; layers consist of disjoint
one-vertex instruments and two-qubit instruments on hardware edges; classical control is free;
at the end every ancilla is discarded. -/
structure HwCircuit (G : SimpleGraph V) (pos : D ↪ V) (R : Type) where
  /-- Number of terms in the decomposition of each ancilla's initial state. -/
  ancK : Anc pos → ℕ
  /-- The decomposition vectors of each ancilla's initial state. -/
  ancVec : (w : Anc pos) → Fin (ancK w) → Fin 2 → ℂ
  /-- Each ancilla starts in a state of unit trace. -/
  anc_norm : ∀ w, ∑ k, ∑ b, ‖ancVec w k b‖ ^ 2 = 1
  /-- The adaptive layered circuit. -/
  tree : GTree V (HwLocal G) R

namespace HwCircuit

variable {G : SimpleGraph V} {pos : D ↪ V} {R : Type}

/-- Complete Kraus trajectories: initial decomposition indices of the ancillas, a trajectory
of the tree, and the final computational-basis bra on each ancilla. -/
abbrev FTraj (c : HwCircuit G pos R) :=
  ((w : Anc pos) → Fin (c.ancK w)) × c.tree.Traj × (Anc pos → Fin 2)

/-- The trajectory operator `K_β` from the input data space to the output data space: the
product of the layer Kraus operators applied to data ⊗ product ancillas, contracted with the
final local bras. -/
def K (c : HwCircuit G pos R) (β : c.FTraj) : Matrix (D → Fin 2) (D → Fin 2) ℂ :=
  fun x y => ∑ a : Anc pos → Fin 2,
    c.tree.op β.2.1 (fullCfg pos x β.2.2) (fullCfg pos y a) * ∏ w, c.ancVec w (β.1 w) (a w)

/-- The reported label of a trajectory. -/
def report (c : HwCircuit G pos R) (β : c.FTraj) : R := c.tree.report β.2.1

/-- Exact extraction of the syndrome of the check list `C`: for every reported syndrome `s`
and every operator `ρ` on the data, `∑_{β : m(β) = s} K_β ρ K_β† = Π_s ρ Π_s`. -/
def IsExact (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2)) : Prop :=
  ∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ),
    ∑ β ∈ Finset.univ.filter (fun β => c.report β = s), c.K β * ρ * (c.K β)ᴴ =
      C.proj s * ρ * C.proj s

/-- Exact extraction up to a recorded Pauli frame (Proposition A.2): the circuit reports a
syndrome and a Pauli frame `v`, and `∑_{β : s(β) = s} P(v_β)† K_β ρ K_β† P(v_β) = Π_s ρ Π_s`. -/
def IsFramedExact (C : PauliList D) (c : HwCircuit G pos ((Fin C.r → ZMod 2) × BinVec D)) :
    Prop :=
  ∀ (s : Fin C.r → ZMod 2) (ρ : Matrix (D → Fin 2) (D → Fin 2) ℂ),
    ∑ β ∈ Finset.univ.filter (fun β => (c.report β).1 = s),
      (pauliOp (c.report β).2)ᴴ * c.K β * ρ * (c.K β)ᴴ * pauliOp (c.report β).2 =
      C.proj s * ρ * C.proj s

/-- `depth(C)`: the largest number of quantum layers on a nonzero complete trajectory. -/
def depth (c : HwCircuit G pos R) : ℕ := by
  classical
  exact (Finset.univ.filter fun β : c.FTraj => c.K β ≠ 0).sup fun β => c.tree.layers β.2.1

/-- `g_L(β)`: the number of two-qubit operations of the trajectory on edges of `∂L`. -/
def cross (c : HwCircuit G pos R) (L : Finset V) (β : c.FTraj) : ℕ :=
  c.tree.countWith (fun p => p.Crosses L) β.2.1

/-- Number of crossing operations of the trajectory that also satisfy `P`. -/
def crossWith (c : HwCircuit G pos R) (L : Finset V) (P : QOp V → Prop) (β : c.FTraj) : ℕ :=
  c.tree.countWith (fun p => p.Crosses L ∧ P p) β.2.1

/-- The worst case, over nonzero trajectories, of the number of layers containing a primitive
satisfying `P`. -/
def worstLayersWith (c : HwCircuit G pos R) (P : QOp V → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun β : c.FTraj => c.K β ≠ 0).sup
    fun β => c.tree.layersWith P β.2.1

/-- `T_2(C)`: the largest number, over nonzero trajectories, of layers containing a two-qubit
operation (Appendix F.1, p. 65). -/
def T2 (c : HwCircuit G pos R) : ℕ := c.worstLayersWith QOp.IsTwoQubit

/-- Every primitive of the circuit satisfies `P`. -/
def AllPrims (c : HwCircuit G pos R) (P : QOp V → Prop) : Prop := c.tree.AllPrims P

end HwCircuit

/-- `κ(S, G_hw) = max_{L : |∂L| > 0} χ_{Q∩L}(S) / |∂L|`, with the empty maximum `0`
(eq. (3.5), p. 16).  The supremum is over a finite type, so it is a maximum when some region has
nonempty boundary and `0` (= `sSup ∅`) otherwise. -/
def kappa (G : SimpleGraph V) (pos : D ↪ V) (S : Submodule (ZMod 2) (BinVec D)) : ℝ :=
  ⨆ L : {L : Finset V // 0 < (edgeBoundary G L).card},
    (chi S (dataIn pos L.1 : Set D) : ℝ) / ((edgeBoundary G L.1).card : ℝ)

/-- A set of edges is a matching: distinct edges share no vertex. -/
def IsMatching (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v, v ∈ e → v ∉ f

/-- `ν_L`: the size of a largest matching of boundary edges of `L` (Remark 3.6, p. 17). -/
def bdryMatching (G : SimpleGraph V) (L : Finset V) : ℕ := by
  classical
  exact ((edgeBoundary G L).powerset.filter IsMatching).sup Finset.card

end IntrinsicCutCost

end


