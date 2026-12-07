-- Prove2me | Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
-- name    : FTOneShotEnt_Moves
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:22:41.928427+00:00
-- url     : https://prove2.me/theorems/fa9df6b4-3cbf-5d0b-9505-8bd8155a9646
-- title:
--   Rectangles, adaptive read-once linear rectangles, inflation and substitution moves, alternating form, $\Delta$-reduction and the bilinear array $B_{2r}$
-- statement:
--   Space-time regions of a circuit and the circuit transformations of Sections 5.1-5.3.
--
--   **Rectangles.** A rectangle $\mathcal R(\Omega,t,\Delta)=\{t,\dots,t+\Delta\}\times\Omega$ is a set of wires; its interior is $\{t+1,\dots,t+\Delta-1\}\times\Omega$, its left and right boundaries are $\{t\}\times\Omega$ and $\{t+\Delta\}\times\Omega$, and its operations are those of the layers $t+1,\dots,t+\Delta$ on $\Omega$. It is valid for $C$ if no such operation crosses the boundary of $\Omega$, and unitary if these operations are one- and two-qubit unitaries (identities and classically controlled unitaries included). The unitary $C_{\mathcal R}$ of a unitary rectangle is the product of these operations.
--
--   **Adaptive rectangles (Fig. 20).** An adaptive rectangle on $\Omega=\Omega_1\sqcup\Omega_2$ of depth $2$ measures every qubit of $\Omega_1$ in its first layer (outcome $z\in\mathbb F_2^{\Omega_1}$) while $\Omega_2$ idles, and in its second layer re-prepares $\Omega_1$ in $|0\rangle$ and applies the adaptive Pauli correction $P(z)$ on $\Omega_2$. It is linear if $P(z)=X(Az)Z(Bz)$ for $\mathbb F_2$-linear $A,B:\mathbb F_2^{\Omega_1}\to\mathbb F_2^{\Omega_2}$, and read-once if $z$ is used by no other operation of the circuit. For a fault $F$, the flip vector $e(F)\in\mathbb F_2^{\Omega_1}$ marks the qubits whose left-boundary fault has an $X$ component (Eq. (5.11)), and the noise $L=\prod_jL_j$ applies $P_j(e_j)$ on the right boundary of each rectangle (proof of Lemma 5.1.5).
--
--   **Moves (Section 5.2).** A depth-$m$ inflation move writes $C=C_D\circ\cdots\circ C_1$ as a product of nonempty subcircuits and inserts $m$ identity layers after each: $\tilde C(m)=\mathrm{id}^{\circ m}\circ C_D\circ\cdots\circ\mathrm{id}^{\circ m}\circ C_1$ (Eq. (5.16)). A substitution move of depth $\Delta$ replaces, in pairwise disjoint valid rectangles of depth at most $\Delta$ whose subcircuits are unitary, the subcircuit $C_{\mathcal R_j}$ by a unitary circuit of the same depth and the same action (Eq. (5.22)), leaving everything else unchanged. A circuit is in alternating form if its odd layers consist of preparations, measurements and identities and its even layers of one- and two-qubit unitaries (Lemma 5.2.6).
--
--   **Locality transformations (Section 5.3).** $\chi'(G)$ is the edge chromatic number. $\operatorname{pdepth}_G(\pi)\le\Delta$ means that the permutation $\pi$ is a product of at most $\Delta$ layers of disjoint transpositions of neighbouring vertices of $G$ (Definition 5.3.2). $G'$ $\Delta$-reduces to $G$ (Definitions 5.3.3, 5.3.4) if for some proper edge colouring $E'=E'_1\sqcup\cdots\sqcup E'_{\chi'(G')}$ there are permutations $\pi_\alpha$ with $\pi_\alpha(E'_\alpha)\subseteq E$ and $\operatorname{pdepth}_G(\pi_\alpha)\le\Delta$. The bilinear array $B_{2r}$ on $\{1,\dots,2r\}$ (Fig. 24b) has the rungs $\{2a-1,2a\}$, $a\in[r]$, and the rails $\{u,u+2\}$, which for even $r$ are $E'_2\cup E'_3$ of p. 55.
--
--   These are the moves under which local stochastic Pauli noise is preserved (Lemmas 5.2.4-5.2.6, 7.1.1) and the geometric reductions behind the 1D construction.
--
--   **Formalization Note** Layers and wires are $0$-indexed; the rectangle keeps the paper's coordinate $t$, so its operations are the $0$-indexed layers $t,\dots,t+\Delta-1$. The value $t=0$ is admitted (the rectangle starts at the first layer and its left boundary is the circuit input, which carries no wire); the adaptive rectangle's measurement and correction layers are the paper's layers $t+1$ and $t+2$, the layers spanned by its wires. A substitution move of depth $\Delta$ allows rectangles of depth at most $\Delta$, and the two subcircuits must agree for every measurement record.
-- source:
--   arXiv:2604.05870v1, Section 5.1 (pp. 42-44, Fig. 20, Eq. (5.11), proof of Lemma 5.1.5 p. 45), Section 5.2 (Eqs. (5.16), (5.22), Lemma 5.2.6, pp. 48-51), Section 5.3 (Definitions 5.3.2-5.3.4, pp. 51-54; path graph and bilinear array, p. 55, Fig. 24, p. 57)

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits

/-!
# Rectangles, circuit moves and locality transformations

Harley and König, arXiv:2604.05870v1: Section 5.1 (rectangles, unitary subcircuits, adaptive
read-once linear rectangles, Fig. 20, Eq. (5.11)), Section 5.2 (inflation move, Eq. (5.16);
substitution move, Eq. (5.22); alternating form, Lemma 5.2.6), Section 5.3 (edge chromatic
number, Definitions 5.3.2–5.3.4, the path graph `P_{2r}` and the bilinear array `B_{2r}`, Fig. 24).

Layers and wires are `0`-indexed as in `Def_FTOneShotEnt_Circuits`: the wire `(w, v)` is qubit `v`
after the `0`-indexed layer `w`, i.e. the paper's wire `(w+1, v)`. A rectangle `R(Ω, t, Δ)` keeps
the paper's coordinate `t`: it consists of the paper's wires `{t, …, t+Δ} × Ω` (the `0`-indexed
wires `w` with `t ≤ w+1 ≤ t+Δ`), and its operations are those of the paper's layers
`t+1, …, t+Δ` (the `0`-indexed layers `t, …, t+Δ−1`) on `Ω`. The value `t = 0` is allowed: the
rectangle then starts at the first layer and its left boundary is the circuit input, which
carries no wire.
-/

namespace FTOneShotEnt

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Pauli of a fault on the wire `(s, v)` (the identity if `s` is not a layer). -/
def Fault.at {D : ℕ} (F : Fault D V) (s : ℕ) (v : V) : Pauli :=
  if h : s < D then F ⟨s, h⟩ v else Pauli.I

/-! ### Propagating Paulis through Clifford unitaries -/

/-- The Pauli string `Q` (modulo phase) with `U P U† ∝ Q`, when it exists (for a Clifford unitary
`U` it does, and it is unique); `P` itself otherwise. -/
noncomputable def conjPauli (U : Op V) (P : V → Pauli) : V → Pauli := by
  classical
  exact if h : ∃ Q : V → Pauli, ∃ c : ℂ, U * pauliOp P * Uᴴ = c • pauliOp Q then h.choose else P

/-- The unitary `C_{D−1} ⋯ C_{s+1}` of the layers after layer `s` of a unitary circuit (the
product of the layers' unitaries, later layers to the left). -/
noncomputable def Circuit.unitaryAfter (C : Circuit V) (s : ℕ) : Op V :=
  (((List.range C.depth).filter fun t => decide (s < t)).map fun t =>
    layerKraus (C.layerAt t) (fun _ => 0) (fun _ => 0)).reverse.prod

/-! ### Rectangles -/

/-- A rectangle `R(Ω, t, Δ) = {t, …, t+Δ} × Ω` (Section 5.1). -/
structure Rect (V : Type*) where
  Ω : Finset V
  t : ℕ
  Δ : ℕ

namespace Rect

/-- The (`0`-indexed) wire `(w, v)` belongs to `R` (the paper's wire `(w+1, v)` lies in
`{t, …, t+Δ} × Ω`). -/
def Mem (R : Rect V) (w : ℕ) (v : V) : Prop := R.t ≤ w + 1 ∧ w + 1 ≤ R.t + R.Δ ∧ v ∈ R.Ω

/-- The wire `(w, v)` lies in the interior `int(R) = {t+1, …, t+Δ−1} × Ω`. -/
def InInterior (R : Rect V) (w : ℕ) (v : V) : Prop :=
  R.t + 1 ≤ w + 1 ∧ w + 2 ≤ R.t + R.Δ ∧ v ∈ R.Ω

/-- The wire `(w, v)` lies on the left boundary `∂ℓR = {t} × Ω`. -/
def OnLeft (R : Rect V) (w : ℕ) (v : V) : Prop := w + 1 = R.t ∧ v ∈ R.Ω

/-- The location (`0`-indexed layer `s`, qubit `v`) is in the operation region of `R`: the paper's
layers `t+1, …, t+Δ`, qubits `Ω`. -/
def InOps (R : Rect V) (s : ℕ) (v : V) : Prop := R.t ≤ s ∧ s < R.t + R.Δ ∧ v ∈ R.Ω

/-- `R` is a valid rectangle for `C`: `1 ≤ Δ`, its wires are wires of `C`, and no operation of the
paper's layers `t+1, …, t+Δ` crosses the boundary of `Ω`. -/
def IsValidFor (R : Rect V) (C : Circuit V) : Prop :=
  1 ≤ R.Δ ∧ R.t + R.Δ ≤ C.depth ∧
    ∀ s, R.t ≤ s → s < R.t + R.Δ → ∀ g ∈ C.layerAt s, g.support ⊆ R.Ω ∨ Disjoint g.support R.Ω

/-- `R` is a valid rectangle whose subcircuit `C_R` is unitary: it only contains one- and
two-qubit unitaries, identities and classically controlled unitaries. -/
def IsUnitaryFor (R : Rect V) (C : Circuit V) : Prop :=
  R.IsValidFor C ∧
    ∀ s, R.t ≤ s → s < R.t + R.Δ → ∀ g ∈ C.layerAt s, g.support ⊆ R.Ω → g.IsUnitaryGate

end Rect

/-- Rectangles of a family are pairwise disjoint (as sets of wires). -/
def PairwiseDisjointRects {m : ℕ} (R : Fin m → Rect V) : Prop :=
  ∀ i j, i ≠ j → ∀ s v, ¬ ((R i).Mem s v ∧ (R j).Mem s v)

/-- The unitary `C_R` of the subcircuit of `C` in the rectangle `R` on the record `x`: the product,
in time order, of the unitaries of the gates of the paper's layers `t+1, …, t+Δ` acting inside
`Ω`. -/
def regionOp (C : Circuit V) (R : Rect V) (x : Record) : Op V :=
  ((List.range R.Δ).map fun i =>
    (((C.layerAt (R.t + i)).filter fun g => decide (g.support ⊆ R.Ω)).map
      (Gate.unitaryPart x)).prod).reverse.prod

/-! ### Adaptive rectangles (Fig. 20) -/

/-- An adaptive linear rectangle (Section 5.1, Fig. 20): the paper's wires `{t, t+1, t+2} × Ω`,
`Ω = Ω₁ ∪ Ω₂`. In the paper's layer `t+1` (the `0`-indexed layer `t`) every qubit `q` of `Ω₁` is
measured (outcome recorded under the label `lbl q`, giving `z ∈ 𝔽₂^{Ω₁}`) while `Ω₂` idles; in the
paper's layer `t+2` (`0`-indexed `t+1`) every qubit of `Ω₁` is re-prepared in `|0⟩` and the adaptive
Pauli correction `P(z) = X(Az) Z(Bz)` is applied to `Ω₂`, with `𝔽₂`-linear maps given by the
matrices `A, B` (entry `A q₂ q₁` for `q₂ ∈ Ω₂`, `q₁ ∈ Ω₁`). -/
structure AdaptiveRect (V : Type*) where
  Ω₁ : Finset V
  Ω₂ : Finset V
  t : ℕ
  lbl : V → ℕ
  A : V → V → Fin 2
  B : V → V → Fin 2

namespace AdaptiveRect

/-- The qubits `Ω = Ω₁ ∪ Ω₂`. -/
def Ω (R : AdaptiveRect V) : Finset V := R.Ω₁ ∪ R.Ω₂

/-- The Pauli correction `P(z) = X(Az) Z(Bz)` on `Ω₂` for the outcomes `z` on `Ω₁`. -/
def correction (R : AdaptiveRect V) (z : V → Fin 2) : V → Pauli := fun q =>
  if q ∈ R.Ω₂ then (∑ q₁ ∈ R.Ω₁, R.A q q₁ * z q₁, ∑ q₁ ∈ R.Ω₁, R.B q q₁ * z q₁) else Pauli.I

/-- The (`0`-indexed) wire `(w, v)` belongs to `R`. -/
def Mem (R : AdaptiveRect V) (w : ℕ) (v : V) : Prop := R.t ≤ w + 1 ∧ w + 1 ≤ R.t + 2 ∧ v ∈ R.Ω

/-- Left boundary `∂ℓR = {t} × Ω` (the paper's wire `t`, `0`-indexed `t − 1`). -/
def OnLeft (R : AdaptiveRect V) (w : ℕ) (v : V) : Prop := w + 1 = R.t ∧ v ∈ R.Ω

/-- Interior `Int(R) = {t+1} × Ω` (`0`-indexed wire `t`). -/
def InInterior (R : AdaptiveRect V) (w : ℕ) (v : V) : Prop := w = R.t ∧ v ∈ R.Ω

/-- `R` is an adaptive linear rectangle of the circuit `C` (Fig. 20). -/
def IsFor (R : AdaptiveRect V) (C : Circuit V) : Prop :=
  Disjoint R.Ω₁ R.Ω₂ ∧ R.t + 2 ≤ C.depth ∧
    (∀ q ∈ R.Ω₁, Gate.meas q (R.lbl q) ∈ C.layerAt R.t) ∧
    (∀ q ∈ R.Ω₂, Gate.idle q ∈ C.layerAt R.t) ∧
    (∀ q ∈ R.Ω₁, Gate.prep q ∈ C.layerAt (R.t + 1)) ∧
    ∃ U : Record → Op V, Gate.ctrl R.Ω₂ U ∈ C.layerAt (R.t + 1) ∧
      ∀ x, ∃ c : ℂ, U x = c • pauliOp (R.correction fun q => x (R.lbl q))

/-- `R` is read-once in `C`: its measurement outcomes are used by no classically controlled
operation of `C` other than its own correction. -/
def IsReadOnce (R : AdaptiveRect V) (C : Circuit V) : Prop :=
  ∀ s S U, Gate.ctrl S U ∈ C.layerAt s → ¬ (s = R.t + 1 ∧ S = R.Ω₂) →
    ∀ x y : Record, (∀ l, (∀ q ∈ R.Ω₁, l ≠ R.lbl q) → x l = y l) → U x = U y

/-- The measurement-flip indicator `e(F) ∈ 𝔽₂^{Ω₁}` of Eq. (5.11): `e_q = 1` iff the fault on the
left-boundary wire of `q` (the paper's wire `t`) has an `X` component (`X` or `Y`); `e = 0` if the
rectangle starts at the first layer (`t = 0`, no left-boundary wire). -/
def flipBits {D : ℕ} (R : AdaptiveRect V) (F : Fault D V) : V → Fin 2 :=
  fun q => if q ∈ R.Ω₁ ∧ 1 ≤ R.t then (F.at (R.t - 1) q).1 else 0

end AdaptiveRect

/-- The stochastic Pauli noise `L = ∏_j L_j` of the proof of Lemma 5.1.5 (p. 45): on the right
boundary `{t_j + 2} × Ω_{j,2}` of each rectangle (`0`-indexed wire `t_j + 1`) it is the correction
`P_j(e_j)` caused by the measurement flips `e_j = e_j(F)`, and the identity elsewhere. -/
def measFlipNoise {D m : ℕ} (R : Fin m → AdaptiveRect V) (F : Fault D V) : Fault D V :=
  fun s v => ∑ j, if s.val = (R j).t + 1 ∧ v ∈ (R j).Ω₂ then
    (R j).correction ((R j).flipBits F) v else Pauli.I

/-- Adaptive rectangles of a family are pairwise disjoint (as sets of wires). -/
def PairwiseDisjointAdaptiveRects {m : ℕ} (R : Fin m → AdaptiveRect V) : Prop :=
  ∀ i j, i ≠ j → ∀ s v, ¬ ((R i).Mem s v ∧ (R j).Mem s v)

/-! ### Circuit moves (Section 5.2) -/

/-- A layer of identities on all qubits. -/
noncomputable def idleLayer (V : Type*) [Fintype V] : List (Gate V) :=
  (Finset.univ : Finset V).toList.map Gate.idle

/-- `C̃` is the result of a depth-`m` inflation move applied to `C` (Eq. (5.16)): `C` is the
product `C_D ∘ ⋯ ∘ C_1` of nonempty subcircuits (blocks of consecutive layers), and
`C̃ = id^{∘m} ∘ C_D ∘ ⋯ ∘ id^{∘m} ∘ C_1`. -/
def IsInflationMove (m : ℕ) (C C' : Circuit V) : Prop :=
  ∃ blocks : List (List (List (Gate V))), (∀ b ∈ blocks, b ≠ []) ∧ C.layers = blocks.flatten ∧
    C'.layers = (blocks.map fun b => b ++ List.replicate m (idleLayer V)).flatten

/-- `C̃` is the result of a subcircuit substitution move of depth at most `Δ` applied to `C`
(Lemma 5.2.5): there are pairwise disjoint rectangles `R_j`, valid for both circuits, of depth at
most `Δ`, in which both subcircuits are unitary and have the same action (for every record), and
`C̃` agrees with `C` outside the operation regions of the rectangles. -/
def IsSubstitutionMove (Δ : ℕ) (C C' : Circuit V) : Prop :=
  C'.depth = C.depth ∧
    ∃ (m : ℕ) (R : Fin m → Rect V), PairwiseDisjointRects R ∧
      (∀ j, (R j).IsUnitaryFor C ∧ (R j).IsUnitaryFor C' ∧ (R j).Δ ≤ Δ) ∧
      (∀ j x ρ, conj (regionOp C (R j) x) ρ = conj (regionOp C' (R j) x) ρ) ∧
      ∀ s v, (∀ j, ¬ (R j).InOps s v) → C'.gateAt s v = C.gateAt s v

/-- `C` is in alternating form (Lemma 5.2.6): its odd layers (the paper's numbering; even in the
`0`-indexed numbering) consist of preparations, measurements and identities, and its even layers
of one- and two-qubit unitaries (identities and classically controlled unitaries included). -/
def Circuit.IsAlternatingForm (C : Circuit V) : Prop :=
  ∀ t < C.depth, (Even t → ∀ g ∈ C.layerAt t, g.IsPrepMeasIdle) ∧
    (Odd t → ∀ g ∈ C.layerAt t, g.IsUnitaryGate)

/-! ### Edge colourings, parallel swap depth and Δ-reduction (Section 5.3) -/

/-- A proper edge colouring of `G` with `k` colours: edges sharing a vertex get different
colours. -/
def IsEdgeColoring (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → c e ≠ c f

/-- The subgraph of `G` formed by the edges of colour `α` under the edge colouring `c` (the colour
class `E_α` of Lemma 5.3.1). -/
def colourClass (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) (α : Fin k) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = α}

/-- The edge chromatic number `χ'(G)` (the chromatic number of the line graph). -/
noncomputable def edgeChromaticNumber (G : SimpleGraph V) : ℕ := G.lineGraph.chromaticNumber.toNat

/-- `pdepth_G(π) ≤ Δ` (Definition 5.3.2): `π` is a product of at most `Δ` layers, each a product
of disjoint transpositions of neighbouring vertices of `G`. -/
def PDepthLE (G : SimpleGraph V) (π : Equiv.Perm V) (Δ : ℕ) : Prop :=
  ∃ layers : List (List (V × V)), layers.length ≤ Δ ∧
    (∀ M ∈ layers, (∀ e ∈ M, G.Adj e.1 e.2) ∧
      M.Pairwise fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
    π = (layers.map fun M => (M.map fun e => Equiv.swap e.1 e.2).prod).prod

/-- `G'` `Δ`-reduces to `G` (Definitions 5.3.3, 5.3.4): for some proper edge colouring of `G'` with
`χ'(G')` colours there are permutations `π_α` with `π_α(E'_α) ⊆ E` and `pdepth_G(π_α) ≤ Δ`. -/
def DeltaReduces (G' G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∃ c : G'.edgeSet → Fin (edgeChromaticNumber G'), IsEdgeColoring G' c ∧
    ∃ π : Fin (edgeChromaticNumber G') → Equiv.Perm V,
      (∀ α (e : G'.edgeSet), c e = α → (e : Sym2 V).map (π α) ∈ G.edgeSet) ∧
        ∀ α, PDepthLE G (π α) Δ

/-- The bilinear array `B_{2r}` (Fig. 24b, p. 55) on the vertices `0, …, 2r−1` (the paper's
`1, …, 2r`): the rungs `{2a, 2a+1}` (`E'_1`, all `r` rungs of Fig. 24b) and the rails
`{u, u+2}` (`E'_2 ∪ E'_3` for even `r`). -/
def bilinearArray (r : ℕ) : SimpleGraph (Fin (2 * r)) :=
  SimpleGraph.fromRel fun u v => u.val / 2 = v.val / 2 ∨ u.val + 2 = v.val

end FTOneShotEnt


