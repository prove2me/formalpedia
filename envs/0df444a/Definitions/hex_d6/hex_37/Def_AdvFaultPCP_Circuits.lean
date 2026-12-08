-- Prove2me | Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits
-- name    : AdvFaultPCP_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:37:41.095075+00:00
-- url     : https://prove2.me/theorems/d6378dbc-eb64-5a26-8e53-55590eb069f3
-- title:
--   Gates $\mathrm{Init},\mathrm{Term},X^a,CX^a,CCX^a$, circuits, transcripts, faults, gate decompositions, sequential and parallel composition
-- statement:
--   Definitions 2.9-2.11 (pp. 15-16), 2.13 (p. 17), 2.20 (p. 19), and the compositions of Lemmas 2.22, 2.24.
--
--   - A gate is a map $\mathbb F_q^{m_{in}}\to\mathbb F_q^{m_{out}}$; $\mathrm{Init}(0)=0$, $\mathrm{Term}(x)=0$, $X^a(x)=x+a$, $CX^a(x_1,x_2)=(x_1,ax_1+x_2)$, $CCX^a(x_1,x_2,x_3)=(x_1,x_2,ax_1x_2+x_3)$; $\mathcal G=\{\mathrm{Init},\mathrm{Term},X^*,CX^*,CCX^*\}$.
--   - A circuit on dits $N$: time $T$, active sets $N_0,\dots,N_T$, layers $R_t:\mathbb F_q^{N_{t-1}}\to\mathbb F_q^{N_t}$ (stored as maps on full states and always masked to the active set). A fault $F=(F_1,\dots,F_T)$; $R[F]$ and its run; $\mathrm{supp}(F)\subseteq N^{\sqcup T}$ (pairs $(j,t)$ with $F_t$ not the identity on dit $j$); the support of the transcript $\mathrm{tran}(R[F];y)$ (pairs $(j,t)$, $0\le t\le T$); additive faults $F_t(y)=y+f_t$.
--   - Input/output labels, the function $R(\cdot):\mathbb F_q^{K_{in}}\to\mathbb F_q^{K_{out}}$, the set of dits used.
--   - A layer is realized by gate applications on disjoint dits covering $N_{t-1}$ and $N_t$ whose first $\min\{m_{in},m_{out}\}$ input and output dits coincide (no free permutations); $R$ uses gate set $G$ if every layer is so realized by gates of $G$ and identity gates.
--   - Sequential composition $R^2\circ R^1$ and parallel composition $R^1\sqcup R^2$.
--
--   **Formalization Note** Identity gates are always allowed in "uses gate set $G$": every dit is acted on in every timestep, possibly by an identity gate (p. 16), and the paper's circuits over $\{\mathrm{Init},\mathrm{Term},CX^*\}$ idle dits.
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Definitions 2.9-2.11, 2.13, 2.20, pp. 15-19

import Mathlib

set_option autoImplicit false

/-!
# Gates, circuits, transcripts, faults and gate decompositions

A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, *Classical Adversarial
Fault-Tolerance and PCPs*, arXiv:2608.16860v1, Definitions 2.9-2.11 (pp. 15-16),
Definition 2.13 (p. 17), Definition 2.20 (p. 19), Lemmas 2.22 and 2.24 (pp. 20, 22).

**Gates** (Definition 2.9): a gate with `m_in` inputs and `m_out` outputs is a function
`F^{m_in} → F^{m_out}`. Definition 2.10 lists `Init : {0} → F` (`m_in = 0`), `Term : F → {0}`
(`m_out = 0`), `X^a`, `CX^a`, `CCX^a`; `stdGates F = {Init, Term, X^*, CX^*, CCX^*}`.

**Circuits** (Definition 2.11). A circuit `R = (R_1, …, R_T)` on dits `N` has active sets
`N_0, …, N_T ⊆ N` and layer maps `R_t : F^{N_{t-1}} → F^{N_t}`. In Lean `act t = N_t` and
`layer t` is `R_{t+1}`, given as a map on full states `N → F`; the semantics always masks the
state to the active set (`mask`), so `layer t` only matters through the induced map
`F^{N_t} → F^{N_{t+1}}`, and every such map arises. Values of `act`, `layer` at `t ≥ T` are
never used.

**Faults** (Definition 2.13). A fault is `F = (F_1, …, F_T)`, `F_t : F^{N_t} → F^{N_t}`;
`fault t` is `F_{t+1}`. `runF R Fa y t` is the state after `t` timesteps of `R[F]` on input `y`
(post-fault values, as in the paper's transcript). `faultSupp` is `supp F ⊆ N^{⊔T}`, written as
pairs `(j, t)` with `1 ≤ t ≤ T`; a dit `j ∈ N_t` is in `supp F_t` when `F_t` does not act as the
identity on it, i.e. some state changes coordinate `j`. `tranSupp` is the support of
`tran(R[F]; y) ∈ F^{N_0 ⊔ ⋯ ⊔ N_T}`, as pairs `(j, t)` with `0 ≤ t ≤ T`.

**Input/output labels.** A decorated code's codeword dits are labelled by the circuit's input
(or output) dits. `ein : ι → N` is that labelling; `IOLabels` says `ein`, `eout` are bijections
onto `N_0`, `N_T`. `push ein y` places the word `y` on the input dits.

**Gate decompositions.** `LayerRealizes R t apps` says that layer `t` is the direct product of
the gate applications `apps` on disjoint dits covering `N_t` and `N_{t+1}`, the first
`min(m_in, m_out)` input and output dits of each gate being the same dits of `N` (no free
permutations). `UsesGateSet R G`: every layer has such a decomposition with gates in `G` or
identity gates (every dit is acted on in every timestep, possibly by an identity gate; identity
gates are always allowed, as the paper's circuits use them for idling dits).
-/

noncomputable section

open Classical

namespace AdvFaultPCP

/-- A gate acting on `nIn` input and `nOut` output dits: a function `F^{nIn} → F^{nOut}`
(Definition 2.9). -/
structure Gate (F : Type*) where
  /-- number of input dits `m_in` -/
  nIn : ℕ
  /-- number of output dits `m_out` -/
  nOut : ℕ
  /-- the gate's function -/
  f : (Fin nIn → F) → (Fin nOut → F)

namespace Gate

variable {F : Type*}

/-- `Init : {0} → F_q`, `Init(0) = 0` (Definition 2.10). -/
def init [Zero F] : Gate F := ⟨0, 1, fun _ _ => 0⟩

/-- `Term : F_q → {0}` (Definition 2.10). -/
def term : Gate F := ⟨1, 0, fun _ i => i.elim0⟩

/-- `X^a(x) = x + a` (Definition 2.10). -/
def X [Add F] (a : F) : Gate F := ⟨1, 1, fun x _ => x 0 + a⟩

/-- `CX^a(x₁, x₂) = (x₁, a x₁ + x₂)` (Definition 2.10). -/
def CX [Add F] [Mul F] (a : F) : Gate F := ⟨2, 2, fun x => ![x 0, a * x 0 + x 1]⟩

/-- `CCX^a(x₁, x₂, x₃) = (x₁, x₂, a x₁ x₂ + x₃)` (Definition 2.10). -/
def CCX [Add F] [Mul F] (a : F) : Gate F := ⟨3, 3, fun x => ![x 0, x 1, a * x 0 * x 1 + x 2]⟩

/-- The single-dit identity gate (`X^0`). -/
def ident : Gate F := ⟨1, 1, fun x => x⟩

/-- A gate is an identity gate when `m_in = m_out` and it returns its input. -/
def IsIdentity (g : Gate F) : Prop :=
  ∃ h : g.nIn = g.nOut, ∀ x k, g.f x k = x (Fin.cast h.symm k)

/-- The number of dits a gate acts on, `max(m_in, m_out)`. -/
def arity (g : Gate F) : ℕ := max g.nIn g.nOut

end Gate

/-- The gate set `{Init, Term, X^*, CX^*, CCX^*}` over `F_q` (Definition 2.10). -/
def stdGates (F : Type*) [Field F] : Set (Gate F) :=
  {Gate.init, Gate.term} ∪ Set.range Gate.X ∪ Set.range Gate.CX ∪ Set.range Gate.CCX

/-- The gate set `{Init, Term, CX^*}` (Lemmas 3.1, 3.11, 3.12). -/
def initTermCXGates (F : Type*) [Field F] : Set (Gate F) :=
  {Gate.init, Gate.term} ∪ Set.range Gate.CX

/-- A circuit on dits `N` (Definition 2.11): time `T`, active sets `act t = N_t` and layer maps
`layer t = R_{t+1}` (see the module docstring for the masking convention). -/
structure Circuit (F : Type*) (N : Type*) where
  /-- the time `T` -/
  T : ℕ
  /-- the active dits `N_t` -/
  act : ℕ → Finset N
  /-- `layer t` is `R_{t+1} : F^{N_t} → F^{N_{t+1}}` -/
  layer : ℕ → (N → F) → (N → F)

/-- A fault `F = (F_1, …, F_T)`; `Fa t` is `F_{t+1}` (Definition 2.13). -/
abbrev Fault (F : Type*) (N : Type*) := ℕ → (N → F) → (N → F)

namespace Circuit

variable {F N : Type*} [Zero F]

/-- Restrict a state to the dits of `A` (zero elsewhere). -/
def mask (A : Finset N) (s : N → F) : N → F := fun j => if j ∈ A then s j else 0

/-- The trivial fault (every `F_t` the identity). -/
def noFault : Fault F N := fun _ s => s

/-- `runF R Fa y t`: the state of `R[F]` after `t` timesteps on input `y` (Definition 2.13),
`F_t ∘ R_t ∘ ⋯ ∘ F_1 ∘ R_1 (y)`. -/
def runF (R : Circuit F N) (Fa : Fault F N) (y : N → F) : ℕ → N → F
  | 0 => mask (R.act 0) y
  | t + 1 => mask (R.act (t + 1)) (Fa t (mask (R.act (t + 1)) (R.layer t (runF R Fa y t))))

/-- The fault-free run `R_t ∘ ⋯ ∘ R_1 (y)`. -/
def run (R : Circuit F N) (y : N → F) : ℕ → N → F := runF R noFault y

/-- `supp F ⊆ N^{⊔T}` (Definition 2.13): pairs `(j, t)`, `1 ≤ t ≤ T`, `j ∈ N_t`, such that
`F_t` does not act as the identity on dit `j`. -/
def faultSupp (R : Circuit F N) (Fa : Fault F N) : Set (N × ℕ) :=
  {p | 1 ≤ p.2 ∧ p.2 ≤ R.T ∧ p.1 ∈ R.act p.2 ∧
    ∃ s : N → F, (∀ j, j ∉ R.act p.2 → s j = 0) ∧ Fa (p.2 - 1) s p.1 ≠ s p.1}

/-- The support of the transcript `tran(R[F]; y)` (Definitions 2.11, 2.13), as pairs `(j, t)`
with `0 ≤ t ≤ T` and `j ∈ N_t`. -/
def tranSupp (R : Circuit F N) (Fa : Fault F N) (y : N → F) : Set (N × ℕ) :=
  {p | p.2 ≤ R.T ∧ p.1 ∈ R.act p.2 ∧ runF R Fa y p.2 p.1 ≠ 0}

/-- Place a word `y` indexed by labels `ι` on the dits `e(ι) ⊆ N` (zero elsewhere). -/
def push {ι : Type*} (e : ι → N) (y : ι → F) : N → F :=
  fun j => if h : ∃ i, e i = j then y h.choose else 0

/-- The output `R[F](y)` read through the output labels `eout`, on the input word `y` placed
through the input labels `ein`. -/
def outF {ιin ιout : Type*} (R : Circuit F N) (Fa : Fault F N) (ein : ιin → N)
    (eout : ιout → N) (y : ιin → F) : ιout → F :=
  fun i => runF R Fa (push ein y) R.T (eout i)

/-- The function `R(·) : F^{K_in} → F^{K_out}` for input and output dit sets `K_in`, `K_out`
(Definition 2.11). -/
def evalFin (R : Circuit F N) (Kin Kout : Finset N) (x : ↥Kin → F) : ↥Kout → F :=
  outF R noFault (fun j : ↥Kin => (j : N)) (fun j : ↥Kout => (j : N)) x

/-- The labels `ein`, `eout` are bijections onto the input dits `N_0` and the output dits
`N_T`. -/
def IOLabels {ιin ιout : Type*} (R : Circuit F N) (ein : ιin → N) (eout : ιout → N) : Prop :=
  Function.Injective ein ∧ Set.range ein = ↑(R.act 0) ∧
    Function.Injective eout ∧ Set.range eout = ↑(R.act R.T)

/-- The set of dits active at some time `0 ≤ t ≤ T` (the space actually used). -/
def spaceSet (R : Circuit F N) : Finset N := (Finset.range (R.T + 1)).biUnion R.act

/-- On input `x` (a word on the input dits), every output dit has value `v`. -/
def OutputsConst (R : Circuit F N) (x : ↥(R.act 0) → F) (v : F) : Prop :=
  ∀ j ∈ R.act R.T, R.run (push (fun j : ↥(R.act 0) => (j : N)) x) R.T j = v

/-- An additive fault (Definition 2.20): every `F_t(y) = y + f_t`. -/
def IsAdditive [Add F] (R : Circuit F N) (Fa : Fault F N) : Prop :=
  ∀ t, t < R.T → ∃ f : N → F, ∀ s : N → F, (∀ j, j ∉ R.act (t + 1) → s j = 0) →
    ∀ j ∈ R.act (t + 1), Fa t s j = s j + f j

/-- The sequential composition `R² ∘ R¹ = (R¹_1, …, R¹_{T₁}, R²_1, …, R²_{T₂})` on a shared
set of dits (Lemma 2.22). -/
def seqComp (R1 R2 : Circuit F N) : Circuit F N where
  T := R1.T + R2.T
  act t := if t ≤ R1.T then R1.act t else R2.act (t - R1.T)
  layer t := if t < R1.T then R1.layer t else R2.layer (t - R1.T)

/-- The parallel composition `R¹ ⊔ R² = (R¹_1 ⊔ R²_1, …, R¹_T ⊔ R²_T)` on `N₁ ⊔ N₂`
(Lemma 2.24); the time is that of `R¹` (the lemma assumes equal times). -/
def parComp {N1 N2 : Type*} (R1 : Circuit F N1) (R2 : Circuit F N2) : Circuit F (N1 ⊕ N2) where
  T := R1.T
  act t := (R1.act t).disjSum (R2.act t)
  layer t s := Sum.elim (R1.layer t (s ∘ Sum.inl)) (R2.layer t (s ∘ Sum.inr))

end Circuit

/-- One gate application in a layer: a gate with its input dits and output dits in `N`. -/
structure GateApp (F : Type*) (N : Type*) where
  /-- the gate -/
  g : Gate F
  /-- the dits assigned to its inputs -/
  ins : Fin g.nIn → N
  /-- the dits assigned to its outputs -/
  outs : Fin g.nOut → N

/-- The dits a gate application acts on. -/
def GateApp.dits {F N : Type*} (a : GateApp F N) : Finset N :=
  Finset.univ.image a.ins ∪ Finset.univ.image a.outs

/-- Layer `t` of `R` is the direct product of the gate applications `apps` (Definition 2.11):
inputs partition `N_t`, outputs partition `N_{t+1}`, the first `min(m_in, m_out)` inputs and
outputs of each gate are the same dits, and on every state supported on `N_t` the layer computes
each gate's outputs from its inputs. -/
def LayerRealizes {F N : Type*} [Zero F] (R : Circuit F N) (t : ℕ) {m : ℕ}
    (apps : Fin m → GateApp F N) : Prop :=
  Function.Injective (fun p : (Σ a, Fin (apps a).g.nIn) => (apps p.1).ins p.2) ∧
  Set.range (fun p : (Σ a, Fin (apps a).g.nIn) => (apps p.1).ins p.2) = ↑(R.act t) ∧
  Function.Injective (fun p : (Σ a, Fin (apps a).g.nOut) => (apps p.1).outs p.2) ∧
  Set.range (fun p : (Σ a, Fin (apps a).g.nOut) => (apps p.1).outs p.2) = ↑(R.act (t + 1)) ∧
  (∀ a (l : ℕ) (h1 : l < (apps a).g.nIn) (h2 : l < (apps a).g.nOut),
    (apps a).ins ⟨l, h1⟩ = (apps a).outs ⟨l, h2⟩) ∧
  ∀ s : N → F, (∀ j, j ∉ R.act t → s j = 0) →
    ∀ a k, R.layer t s ((apps a).outs k) = (apps a).g.f (s ∘ (apps a).ins) k

/-- `R` uses the gate set `G` (Definition 2.11): every layer is a direct product of gates of `G`
and identity gates. -/
def UsesGateSet {F N : Type*} [Zero F] (R : Circuit F N) (G : Set (Gate F)) : Prop :=
  ∀ t, t < R.T → ∃ (m : ℕ) (apps : Fin m → GateApp F N),
    LayerRealizes R t apps ∧ ∀ a, (apps a).g ∈ G ∨ (apps a).g.IsIdentity

end AdvFaultPCP


