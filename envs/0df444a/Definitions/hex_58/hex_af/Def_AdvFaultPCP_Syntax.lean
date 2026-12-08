-- Prove2me | Definitions.hex_58.hex_af.Def_AdvFaultPCP_Syntax
-- name    : AdvFaultPCP_Syntax
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:01.604726+00:00
-- url     : https://prove2.me/theorems/58af6192-fd24-5bfc-9010-b63d8fa3c78c
-- title:
--   Circuit descriptions, size, word encodings, CSP instances (Definition 6.1) and the CSP $P(R',E_{det})$ of the proof of Theorem 6.2
-- statement:
--   Definitions 2.10-2.11 (size, p. 16), the polynomial-time constructions of Theorem 5.1 (p. 53), Claim 6.3 and Theorem 6.2 (p. 67), Definition 6.1 (p. 67) and the CSP of p. 69.
--
--   - A circuit description lists the input dits (natural numbers) and, layer by layer, the gate applications (label, input dits, output dits); it describes a circuit, is well formed when it uses the labelled gates (Definition 2.11), and has size $|N_0|$ + the number of non-identity gates. Labels for $\{\mathrm{Init},\mathrm{Term},X^*,CX^*,CCX^*\}$ over $\mathbb F_q$; for an arbitrary finite gate set, with an extra identity label.
--   - Words over a 6-letter alphabet encode numbers in binary, lists, gate applications, layers, construction outputs (circuit, detector sets $E_{det,t}$, codeword-dit labels) and CSP instances (variable lists and truth tables). Polynomial time is `Turing.TM2ComputableInPolyTime` between these encodings.
--   - A CSP instance: $n$ variables, constraints $P_j:\mathbb F_2^{B_j}\to\mathbb F_2$; satisfied when $P_j(x|_{B_j})=0$; $\delta$-approximate solutions ($\ge(1-\delta)m$ satisfied); satisfiable; locality $\ell$.
--   - $P(R',E_{det})$: variables the active space-time locations of $R'$; a fault constraint per gate application (value $0$ iff the outputs equal the gate applied to the inputs), a detector constraint $y_{(j,t)}$ per active detector dit, an output constraint $y_{(j,T')}$ per output dit.
--
--   **Formalization Note** Detector constraints are imposed at the timesteps $t$ with $|E_{det,t}|\ge\lambda_{det}$ only. At the other timesteps $2^{E_{det,t}}|_{\ge\lambda_{det}}=\emptyset$, Definition 2.18 says nothing about those dits, and a detector constraint there can make $P$ unsatisfiable for a gadget satisfying all hypotheses of Claim 6.4 (DISPROOF.md); soundness never uses them.
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Definitions 2.11, 6.1, Theorem 5.1 and proof of Theorem 6.2, pp. 16, 53, 67-69

import Mathlib
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits

set_option autoImplicit false

/-!
# Circuit descriptions, their encodings, CSP instances and the CSP of a gadget

A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, *Classical Adversarial
Fault-Tolerance and PCPs*, arXiv:2608.16860v1, Definitions 2.10-2.11 (pp. 15-16; size of a
circuit), Theorem 5.1 (polynomial-time construction, p. 53), Definition 6.1 (p. 67) and the CSP
`P` of the proof of Theorem 6.2 (p. 69).

**Circuit descriptions.** An algorithm takes a circuit as a finite description: `GCirc L` lists
the input dits (natural numbers) and, layer by layer, the gate applications
`(label, input dits, output dits)`, the gate of a label `ℓ` being `gate ℓ`. `toCircuit gate c` is
the circuit it describes (Definition 2.11); `WF gate c` says the description is a circuit using
the gates `gate ℓ` (each layer's inputs partition the active dits, arities match, the first
`min(m_in, m_out)` inputs and outputs coincide). `size gate c = |N_0| + ` the number of
non-identity gates (Definition 2.11).

`StdLabel F` labels the gate set `{Init, Term, X^*, CX^*, CCX^*}` over a finite field `F`.
Circuits over an arbitrary finite gate set over `F_2` (Theorem 6.2) use labels `Option ι`,
`none` being the identity gate (identity gates are not counted in the size).

**Encodings.** Words over the alphabet `Sym = Bool ⊕ Fin 4`: numbers in binary
(`Computability.encodeNat`) followed by a separator, lists of numbers followed by another,
gate applications and layers closed by further separators. Constraint truth tables are written
bit by bit. These encodings have length linear in the description size (up to the logarithm of
the labels), so polynomial time in the encoding length is polynomial time in the circuit size
plus its time. `Turing.TM2ComputableInPolyTime` between these encodings is the paper's
"polynomial-time algorithm".

**CSP instances** (Definition 6.1). Variables are `0, …, n-1`; a constraint has a list of
variables `B_j` and a predicate `P_j : F_2^{B_j} → F_2`; it is satisfied by `x` when
`P_j(x|_{B_j}) = 0`. `x` is a `δ`-approximate solution if at least `(1-δ) m` constraints are
satisfied; `P` has locality `ℓ` if every `|B_j| ≤ ℓ` and every variable lies in at most `ℓ` of
the `B_j`.

**The CSP of a gadget** (proof of Theorem 6.2, p. 69): variables are the active space-time
locations `S'` of `R'` (listed time by time, dits in increasing order); fault constraints (value
`0` iff a gate's outputs equal the gate applied to its inputs), detector constraints (the value of
a detector dit), output constraints (the value of an output dit).
-/

noncomputable section

open Classical

namespace AdvFaultPCP

/-- Labels of the gates `Init, Term, X^a, CX^a, CCX^a` over `F`. -/
inductive StdLabel (F : Type) where
  | init : StdLabel F
  | term : StdLabel F
  | x (a : F) : StdLabel F
  | cx (a : F) : StdLabel F
  | ccx (a : F) : StdLabel F

namespace StdLabel

variable {F : Type}

/-- The gate of a label (Definition 2.10). -/
def gate [Field F] : StdLabel F → Gate F
  | init => Gate.init
  | term => Gate.term
  | x a => Gate.X a
  | cx a => Gate.CX a
  | ccx a => Gate.CCX a

/-- The same gate over an extension field (`G_q` of `G_r`, Section 5.1). -/
def map {E : Type} (ι : F → E) : StdLabel F → StdLabel E
  | init => init
  | term => term
  | x a => x (ι a)
  | cx a => cx (ι a)
  | ccx a => ccx (ι a)

/-- A number coding a label (field elements through a fixed enumeration of `F`). -/
def code [Fintype F] : StdLabel F → ℕ
  | init => 0
  | term => 1
  | x a => 2 + 3 * (Fintype.equivFin F a : ℕ)
  | cx a => 3 + 3 * (Fintype.equivFin F a : ℕ)
  | ccx a => 4 + 3 * (Fintype.equivFin F a : ℕ)

end StdLabel

/-- The gates of a finite gate set `gate : ι → Gate F` together with the identity gate (`none`). -/
def optGate {F : Type*} {ι : Type} (gate : ι → Gate F) : Option ι → Gate F
  | none => Gate.ident
  | some i => gate i

/-- A number coding an element of a finite label type. -/
def finCode (L : Type) [Fintype L] (l : L) : ℕ := (Fintype.equivFin L l : ℕ)

/-- A gate application in a circuit description: label, input dits, output dits. -/
structure GApp (L : Type) where
  /-- the gate label -/
  lbl : L
  /-- the input dits, in order -/
  ins : List ℕ
  /-- the output dits, in order -/
  outs : List ℕ

/-- A circuit description: input dits and the layers of gate applications. -/
structure GCirc (L : Type) where
  /-- the input dits `N_0` -/
  inputs : List ℕ
  /-- layer `t` lists the gate applications of `R_{t+1}` -/
  layers : List (List (GApp L))

namespace GCirc

variable {L : Type}

/-- The time `T`. -/
def T (c : GCirc L) : ℕ := c.layers.length

/-- The gate applications of layer `t` (`R_{t+1}`). -/
def layerAt (c : GCirc L) (t : ℕ) : List (GApp L) := c.layers.getD t []

/-- The active dits `N_t`. -/
def act (c : GCirc L) : ℕ → Finset ℕ
  | 0 => c.inputs.toFinset
  | t + 1 => ((c.layerAt t).flatMap GApp.outs).toFinset

/-- The map computed by a list of gate applications on a full state. -/
def layerFun {F : Type*} [Zero F] (gate : L → Gate F) (apps : List (GApp L)) (s : ℕ → F)
    (j : ℕ) : F :=
  match apps.find? (fun a => decide (j ∈ a.outs)) with
  | none => 0
  | some a =>
    if h : a.outs.idxOf j < (gate a.lbl).nOut then
      (gate a.lbl).f (fun i => s (a.ins.getD i 0)) ⟨a.outs.idxOf j, h⟩
    else 0

/-- The circuit described (Definition 2.11). -/
def toCircuit {F : Type*} [Zero F] (gate : L → Gate F) (c : GCirc L) : Circuit F ℕ :=
  ⟨c.T, c.act, fun t => layerFun gate (c.layerAt t)⟩

/-- The description is a circuit using the gates `gate ℓ` (Definition 2.11). -/
def WF {F : Type*} (gate : L → Gate F) (c : GCirc L) : Prop :=
  c.inputs.Nodup ∧ ∀ t, t < c.T →
    (∀ a ∈ c.layerAt t, a.ins.length = (gate a.lbl).nIn ∧ a.outs.length = (gate a.lbl).nOut ∧
      a.ins.take (min (gate a.lbl).nIn (gate a.lbl).nOut) =
        a.outs.take (min (gate a.lbl).nIn (gate a.lbl).nOut)) ∧
    ((c.layerAt t).flatMap GApp.ins).Nodup ∧
    ((c.layerAt t).flatMap GApp.ins).toFinset = c.act t ∧
    ((c.layerAt t).flatMap GApp.outs).Nodup

/-- The size: number of input dits plus number of non-identity gates (Definition 2.11). -/
def size {F : Type*} (gate : L → Gate F) (c : GCirc L) : ℕ :=
  c.inputs.length + (c.layers.flatten.filter (fun a => decide ¬ (gate a.lbl).IsIdentity)).length

end GCirc

/-- The encoding alphabet: bits and four separators. -/
abbrev Sym : Type := Bool ⊕ Fin 4

/-- A number in binary, closed by separator `0`. -/
def encNat (k : ℕ) : List Sym := (Computability.encodeNat k).map Sum.inl ++ [Sum.inr 0]

/-- A list of numbers, closed by separator `1`. -/
def encNats (l : List ℕ) : List Sym := l.flatMap encNat ++ [Sum.inr 1]

/-- A gate application, closed by separator `2`. -/
def encGApp {L : Type} (code : L → ℕ) (a : GApp L) : List Sym :=
  encNat (code a.lbl) ++ encNats a.ins ++ encNats a.outs ++ [Sum.inr 2]

/-- A circuit description: its inputs, then each layer closed by separator `3`. -/
def encGCirc {L : Type} (code : L → ℕ) (c : GCirc L) : List Sym :=
  encNats c.inputs ++ c.layers.flatMap (fun l => l.flatMap (encGApp code) ++ [Sum.inr 3])

/-- The input of the construction of Theorem 5.1: the dit set `N̄` (as a list) and `R̄`. -/
def encSetCirc {L : Type} (code : L → ℕ) (p : List ℕ × GCirc L) : List Sym :=
  encNats p.1 ++ encGCirc code p.2

/-- The output of the construction of Theorem 5.1: a circuit description, its detector sets
`E_{det,t}` (`t = 1, …, T`), and the dits labelling the codeword dits of the input and output
codes (codeword dit `i` sits on dit `inLab[i]`, resp. `outLab[i]`). -/
structure GadgetOut (L : Type) where
  /-- the circuit `R` -/
  circ : GCirc L
  /-- `det[t-1] = E_{det,t}` -/
  det : List (List ℕ)
  /-- input codeword dit labels -/
  inLab : List ℕ
  /-- output codeword dit labels -/
  outLab : List ℕ

namespace GadgetOut

variable {L : Type}

/-- The detector set `E_{det,t}` (`t ≥ 1`). -/
def detSet (g : GadgetOut L) (t : ℕ) : Finset ℕ := (g.det.getD (t - 1) []).toFinset

/-- The dit carrying input codeword dit `i`. -/
def inLabel {n : ℕ} (g : GadgetOut L) (i : Fin n) : ℕ := g.inLab.getD i 0

/-- The dit carrying output codeword dit `i`. -/
def outLabel {n : ℕ} (g : GadgetOut L) (i : Fin n) : ℕ := g.outLab.getD i 0

end GadgetOut

/-- The encoding of a construction output. -/
def encGadgetOut {L : Type} (code : L → ℕ) (g : GadgetOut L) : List Sym :=
  encGCirc code g.circ ++ g.det.flatMap encNats ++ [Sum.inr 3] ++ encNats g.inLab ++
    encNats g.outLab

/-- A constraint: its variables `B_j` (in order) and its predicate `P_j : F_2^{B_j} → F_2`,
applied to the values of the variables in that order. -/
structure Constraint where
  /-- the variables -/
  vars : List ℕ
  /-- the predicate -/
  pred : List (ZMod 2) → ZMod 2

/-- A CSP instance with `nvars` variables and the list (multiset) of constraints `cons`
(Definition 6.1). -/
structure CSP where
  /-- the number of variables -/
  nvars : ℕ
  /-- the constraints -/
  cons : List Constraint

namespace CSP

/-- The number of constraints `m`. -/
def m (P : CSP) : ℕ := P.cons.length

/-- The value of variable `v` under an assignment `x ∈ F_2^{[n]}`. -/
def val (P : CSP) (x : Fin P.nvars → ZMod 2) (v : ℕ) : ZMod 2 :=
  if h : v < P.nvars then x ⟨v, h⟩ else 0

/-- Constraint `c` is satisfied by `x`: `P_j(x|_{B_j}) = 0`. -/
def SatBy (P : CSP) (x : Fin P.nvars → ZMod 2) (c : Constraint) : Prop :=
  c.pred (c.vars.map (P.val x)) = 0

/-- The number of constraints satisfied by `x`. -/
def numSat (P : CSP) (x : Fin P.nvars → ZMod 2) : ℕ :=
  (P.cons.filter (fun c => decide (P.SatBy x c))).length

/-- `x` is a `δ`-approximate solution: at least `(1 - δ) m` constraints are satisfied. -/
def IsApprox (P : CSP) (δ : ℝ) (x : Fin P.nvars → ZMod 2) : Prop :=
  (1 - δ) * (P.m : ℝ) ≤ (P.numSat x : ℝ)

/-- `P` is satisfiable: some assignment satisfies every constraint. -/
def Satisfiable (P : CSP) : Prop := ∃ x, ∀ c ∈ P.cons, P.SatBy x c

/-- Every constraint's variable list is duplicate-free and inside `[n]`. -/
def WF (P : CSP) : Prop := ∀ c ∈ P.cons, c.vars.Nodup ∧ ∀ v ∈ c.vars, v < P.nvars

/-- Locality `ℓ`: `|B_j| ≤ ℓ` and every variable lies in at most `ℓ` of the `B_j`. -/
def Locality (P : CSP) (ℓ : ℕ) : Prop :=
  (∀ c ∈ P.cons, c.vars.length ≤ ℓ) ∧
    ∀ v, v < P.nvars → (P.cons.filter (fun c => decide (v ∈ c.vars))).length ≤ ℓ

end CSP

/-- All lists of length `k` over `F_2`, in a fixed order (truth-table order). -/
def allLists : ℕ → List (List (ZMod 2))
  | 0 => [[]]
  | k + 1 => (allLists k).flatMap (fun l => [0 :: l, 1 :: l])

/-- The encoding of a CSP instance: the number of variables, then each constraint's variables
and truth table. -/
def encCSP (P : CSP) : List Sym :=
  encNat P.nvars ++ P.cons.flatMap (fun c => encNats c.vars ++
    ((allLists c.vars.length).map (fun l => (Sum.inl (decide (c.pred l = 1)) : Sym))) ++
      [Sum.inr 2])

namespace GCirc

variable {L : Type}

/-- The active space-time locations `S' = {(j, t) : 0 ≤ t ≤ T, j ∈ N_t}`, listed time by time. -/
def locs (c : GCirc L) : List (ℕ × ℕ) :=
  (List.range (c.T + 1)).flatMap (fun t => ((c.act t).sort (· ≤ ·)).map (fun j => (j, t)))

/-- The variable index of the location `(j, t)`. -/
def locIdx (c : GCirc L) (p : ℕ × ℕ) : ℕ := (c.locs).idxOf p

/-- The fault constraint of a gate application `a` in timestep `t + 1`: value `0` iff the values
of its output dits at time `t + 1` are the gate applied to the values of its input dits at time
`t`. -/
def faultCons (gate : L → Gate (ZMod 2)) (c : GCirc L) (t : ℕ) (a : GApp L) :
    Constraint :=
  ⟨a.ins.map (fun j => c.locIdx (j, t)) ++ a.outs.map (fun j => c.locIdx (j, t + 1)),
    fun l =>
      if l.drop a.ins.length = List.ofFn ((gate a.lbl).f (fun i => l.getD i 0)) then 0 else 1⟩

/-- The constraint "the value at location `p` is `0`" (detector and output constraints). -/
def zeroCons (c : GCirc L) (p : ℕ × ℕ) : Constraint :=
  ⟨[c.locIdx p], fun l => l.headD 0⟩

end GCirc

/-- The CSP `P(R', E_det)` of the proof of Theorem 6.2 (p. 69) for a circuit description `R'`
over `{Init, Term, X^*, CX^*, CCX^*}` on `F_2`, detector sets `E_{det,t}` and detection
threshold `λ_det`: fault constraints for every gate application, detector constraints for every
active detector dit `j ∈ E_{det,t}`, and output constraints for every output dit. Detector
constraints are imposed only at timesteps with `|E_{det,t}| ≥ λ_det`; at the others
`2^{E_{det,t}}|_{≥λ_det} = ∅`, so the detector dits there carry no fault-detection guarantee
(see the mission notes: without this the completeness claim fails for such gadgets). -/
def cspOfGadget (R' : GCirc (StdLabel (ZMod 2))) (det : ℕ → Finset ℕ) (lamDet : ℝ) : CSP :=
  ⟨R'.locs.length,
    (List.range R'.T).flatMap (fun t =>
        (R'.layerAt t).map (R'.faultCons StdLabel.gate t)) ++
      (List.range R'.T).flatMap (fun t =>
        if lamDet ≤ ((det (t + 1)).card : ℝ) then
          (((det (t + 1)).filter (· ∈ R'.act (t + 1))).sort (· ≤ ·)).map
            (fun j => R'.zeroCons (j, t + 1))
        else []) ++
      ((R'.act R'.T).sort (· ≤ ·)).map (fun j => R'.zeroCons (j, R'.T))⟩

end AdvFaultPCP


