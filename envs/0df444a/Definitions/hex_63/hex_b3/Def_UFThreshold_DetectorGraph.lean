-- Prove2me | Definitions.hex_63.hex_b3.Def_UFThreshold_DetectorGraph
-- name    : UFThreshold_DetectorGraph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T10:09:18.923824+00:00
-- url     : https://prove2.me/theorems/63b3d8a3-d81e-5f5f-b922-60bdf9e9dfea
-- title:
--   Detectors, detector graphs, decoder failure and the logical error rate $p_L$
-- statement:
--   For the circuit of the module `UFThreshold.SurfaceCircuit`, the **detectors** of a face $f$ are, with time index $i\in\{0,\dots,d\}$ (the paper's index is $i+1$),
--
--   $$
--   \hat m_{f,0}=m_{f,0},\qquad \hat m_{f,i}=m_{f,i-1}\oplus m_{f,i}\ \ (1\le i\le d-1),\qquad \hat m_{f,d}=\Big(\bigoplus_{q\in f}\mu_q\Big)\oplus m_{f,d-1}\ \ (f\ \text{a}\ Z\ \text{face}),
--   $$
--
--   where $\mu_q$ is the final $Z$ readout of data qubit $q$; detector values are flips relative to the noiseless run. A detector is **active** if it is flipped. Detectors of $Z$ faces see $X$ errors and detectors of $X$ faces see $Z$ errors.
--
--   The **detector graph** for errors of type $X$ (resp. $Z$) has as vertices the detectors of $Z$ (resp. $X$) faces together with one boundary vertex for each detector. Two detectors are joined when a single pure-$X$ (resp. pure-$Z$) fault flips exactly these two, and a detector is joined to its boundary vertex when a single such fault flips it alone. Each detector carries the spacetime coordinate $(\vec r_f,i)$. **Definition 1** for this circuit says that the measured ancilla observable of every face, conjugated back through the four CNOT steps, equals $s_f$ times the stabilizer of the ancilla's reset state.
--
--   **Decoding the logical $Z$ outcome.** The decoders act on the $X$-error detector graph with the active detectors of a configuration. An edge has observable bit $1$ if the faults realizing it flip the logical outcome, and a correction predicts the parity of its edges with bit $1$. The UF decoder **fails** on a configuration unless the growth stops, an admissible correction exists, and every admissible correction predicts the actual logical flip. The greedy decoder fails unless a greedy run exists and every run predicts it. The **logical error rate** is
--
--   $$
--   p_L=\mathbb P[\text{the decoder fails}].
--   $$
--
--   The **average parallel runtime** for a polynomial cost bound $P$ is $\mathbb E[P(T+S)]$, with $T$ and $S$ as in `UFThreshold.Decoders`.
--
--   These are the quantities bounded by Theorems 3, 4, 5, 8, 11 and Lemmas S1, 9.
--
--   **Formalization Note** The printed definition $\hat m_{f,i}:=m_{f,0}$ if $i=0$, with $i\in[d]=\{1,\dots,d\}$, is read as the first-round detector $\hat m_{f,1}=m_{f,1}$. The final-readout detectors are included: without them a single data $X$ error after the last round flips the logical outcome undetected. With one boundary vertex per detector, distinct boundary edges never share a boundary vertex; a single shared boundary vertex would put all boundary edges at line-graph distance $1$. If the observable bit of an edge were not well defined, the bit is $1$ as soon as one realizing fault flips the outcome (a simulation of the circuit found it well defined for $d=3,4,5,7$). A non-terminating UF growth counts as a failure, and $T+S=+\infty$ for it.
-- source:
--   Yoshida, Lake, Yamasaki, Proof of a finite threshold for the union-find decoder, arXiv:2602.20238v2, Definitions 1-2 and the logical error rate, p. 3; detectors (S12) and coordinates, p. 16; UF decoder p. 3; greedy decoder p. 5; runtime pp. 4-5

import Mathlib
import Definitions.hex_f6.hex_f8.Def_UFThreshold_SurfaceCircuit
import Definitions.hex_ad.hex_38.Def_UFThreshold_Decoders

/-!
Detectors, detector graphs and decoder failure for the surface-code memory experiment
(Yoshida, Lake, Yamasaki, arXiv:2602.20238v2, Definitions 1-2 and the logical error rate, p. 3;
detectors (S12), spacetime coordinates, p. 16; UF and greedy decoders, pp. 3, 5; runtime, pp. 4-5).

**Detectors.** For a face `f` and `i ∈ {0, …, d}` (paper index `i + 1`):
`m̂_{f,0} = m_{f,0}`, `m̂_{f,i} = m_{f,i-1} ⊕ m_{f,i}` for `1 ≤ i ≤ d-1` (S12), and for a Z face the
final-readout detector `m̂_{f,d} = (⊕_{q ∈ f} final readout of q) ⊕ m_{f,d-1}`. X faces have no
final-readout detector (set to `0`, an isolated vertex). Detector values are flips relative to the
noiseless run.

**Detector graphs (Definition 2).** For `X` errors (detected by Z faces) and `Z` errors (detected
by X faces): vertices are the detectors plus one boundary vertex per detector (`Sum.inr v`, the
boundary vertex of the boundary edges at `v`); an edge joins two detectors flipped together by a
single pure-`X` (resp. pure-`Z`) fault, and joins a detector to its boundary vertex when a single
such fault flips that detector alone.
-/

set_option autoImplicit false

open scoped ENNReal NNReal

namespace UFThreshold

/-- Error type: `X` errors (detected by Z faces) or `Z` errors (detected by X faces). -/
inductive ErrType
  | X
  | Z
  deriving DecidableEq

/-- Faces whose detectors see errors of type `τ`. -/
def DetectsFace {d : ℕ} : ErrType → Face d → Prop
  | ErrType.X, f => ¬ f.IsX
  | ErrType.Z, f => f.IsX

instance {d : ℕ} (τ : ErrType) : DecidablePred (DetectsFace (d := d) τ) := fun f => by
  cases τ <;> unfold DetectsFace <;> infer_instance

/-- Detectors for errors of type `τ`: a face of the right type and a time index `i ∈ {0, …, d}`. -/
abbrev Det (d : ℕ) (τ : ErrType) := {f : Face d // DetectsFace τ f} × Fin (d + 1)

open Classical in
/-- Detector flip `m̂_{f,i}` (paper index `i + 1`), including the final-readout detectors of
Z faces (see the module docstring). -/
noncomputable def detFlip {d : ℕ} {τ : ErrType} (c : Config d) (v : Det d τ) : ZMod 2 :=
  let f := v.1.1
  let i := v.2.val
  if i = 0 then measFlip c f 0
  else if i < d then measFlip c f (i - 1) + measFlip c f i
  else if f.IsX then 0
  else (∑ q ∈ Finset.univ.filter (fun q : DataQ d => f.Contains q), finalFlip c q) +
    measFlip c f (d - 1)

/-- The set of detectors (for errors of type `τ`) flipped by a configuration. -/
def flipSet {d : ℕ} (τ : ErrType) (c : Config d) : Set (Det d τ) := {v | detFlip c v ≠ 0}

open Classical in
/-- The configuration with the single fault `P` at location `ℓ`. -/
noncomputable def singleFault {d : ℕ} (ℓ : Loc d) (P : Qubit d → ZMod 2 × ZMod 2) : Config d :=
  fun ℓ' => if ℓ' = ℓ then P else 0

/-- `P` is a pure `τ`-type Pauli (`z` bits zero for `X`, `x` bits zero for `Z`). -/
def IsPureFault {d : ℕ} : ErrType → (Qubit d → ZMod 2 × ZMod 2) → Prop
  | ErrType.X, P => ∀ q, (P q).2 = 0
  | ErrType.Z, P => ∀ q, (P q).1 = 0

/-- Vertices of the detector graph: detectors (`Sum.inl`) and boundary vertices (`Sum.inr v`,
one per detector). -/
abbrev DetVertex (d : ℕ) (τ : ErrType) := Det d τ ⊕ Det d τ

/-- The single pure-`τ` fault `P` at `ℓ` realizes the edge `e`: it flips exactly the two
detectors of `e`, or exactly the detector `u` of a boundary edge `s(u, u_bd)`. -/
def FaultRealizes {d : ℕ} (τ : ErrType) (ℓ : Loc d) (P : Qubit d → ZMod 2 × ZMod 2)
    (e : Sym2 (DetVertex d τ)) : Prop :=
  IsPureFault τ P ∧
    ((∃ u v : Det d τ, u ≠ v ∧ e = s(Sum.inl u, Sum.inl v) ∧
        flipSet τ (singleFault ℓ P) = {u, v}) ∨
      (∃ u : Det d τ, e = s(Sum.inl u, Sum.inr u) ∧ flipSet τ (singleFault ℓ P) = {u}))

/-- The detector graph `G = (V, E)` of Definition 2 for errors of type `τ`. -/
def detGraph (d : ℕ) (τ : ErrType) : SimpleGraph (DetVertex d τ) :=
  SimpleGraph.fromEdgeSet {e | ∃ (ℓ : Loc d) (P : Qubit d → ZMod 2 × ZMod 2), FaultRealizes τ ℓ P e}

/-- Boundary vertices of the detector graph. -/
def detBoundary (d : ℕ) (τ : ErrType) : Set (DetVertex d τ) := Set.range Sum.inr

/-- Spacetime coordinate `(r_f, i)` of a detector, `r_f = (x + 1/2, y + 1/2)` (S5). -/
noncomputable def spacetimeCoord {d : ℕ} {τ : ErrType} (v : Det d τ) : ℝ × ℝ × ℝ :=
  ((v.1.1.x : ℝ) + 1 / 2, (v.1.1.y : ℝ) + 1 / 2, (v.2.val : ℝ))

/-- Euclidean spacetime distance `√(|r_f - r_{f'}|² + |i - i'|²)` of two detectors (17). -/
noncomputable def spacetimeDist {d : ℕ} {τ : ErrType} (u v : Det d τ) : ℝ :=
  Real.sqrt (((spacetimeCoord u).1 - (spacetimeCoord v).1) ^ 2 +
    ((spacetimeCoord u).2.1 - (spacetimeCoord v).2.1) ^ 2 +
    ((spacetimeCoord u).2.2 - (spacetimeCoord v).2.2) ^ 2)

/-- Definition 2's premise: every single pure-`τ` fault flips at most two detectors. -/
def IsGraphlike (d : ℕ) (τ : ErrType) : Prop :=
  ∀ (ℓ : Loc d) (P : Qubit d → ZMod 2 × ZMod 2), IsPureFault τ P →
    (flipSet τ (singleFault ℓ P)).ncard ≤ 2

/-- The measured observable of the ancilla of face `f`: `X_anc` for an X face, `Z_anc` for a
Z face; this is also the stabilizer of its reset state `|+⟩` / `|0⟩`. -/
def measObs {d : ℕ} (f : Face d) : Frame d
  | Sum.inr f' => if f' = f then (if f.IsX then (1, 0) else (0, 1)) else 0
  | Sum.inl _ => 0

open Classical in
/-- The stabilizer generator `s_f` (`X_f` or `Z_f`) on the data qubits. -/
noncomputable def stabOp {d : ℕ} (f : Face d) : Frame d
  | Sum.inl q => if f.Contains q then (if f.IsX then (1, 0) else (0, 1)) else 0
  | Sum.inr _ => 0

/-- Definition 1 in Heisenberg form for one round of the circuit: the ancilla observable measured
at the end of the round, conjugated back through the four CNOT steps, equals `s_f` times the
stabilizer of the ancilla's reset state (Pauli operators up to phase). Hence each round implements
a projective measurement of every `s_f`. -/
def IsSyndromeExtraction (d : ℕ) : Prop :=
  ∀ f : Face d, cnotLayer 0 (cnotLayer 1 (cnotLayer 2 (cnotLayer 3 (measObs f)))) = measObs f + stabOp f

/-! ### Decoding the logical `Z` outcome on the `X`-error detector graph -/

/-- The active detectors (syndrome) of a configuration, as vertices of the `X`-error graph. -/
def syndrome {d : ℕ} (c : Config d) : Set (DetVertex d ErrType.X) :=
  {x | ∃ v, x = Sum.inl v ∧ detFlip c v ≠ 0}

/-- Logical-observable bit of an edge: the faults realizing it flip the logical `Z` outcome. -/
def edgeObs {d : ℕ} (e : Sym2 (DetVertex d ErrType.X)) : Prop :=
  ∃ (ℓ : Loc d) (P : Qubit d → ZMod 2 × ZMod 2), FaultRealizes ErrType.X ℓ P e ∧
    obsFlip (singleFault ℓ P) ≠ 0

/-- The decoder's prediction of the logical flip from a correction `K`: parity of the number of
edges of `K` with observable bit `1`. -/
noncomputable def predictedFlip {d : ℕ} (K : Set (Sym2 (DetVertex d ErrType.X))) : ZMod 2 :=
  ((K ∩ {e | edgeObs e}).ncard : ZMod 2)

/-- Logical failure of the UF decoder on configuration `c`: it is not the case that the UF growth
stops, an admissible correction exists, and every admissible correction predicts the actual
logical flip. -/
def UFFails {d : ℕ} (c : Config d) : Prop :=
  ¬ UFAllCorrectionsSatisfy (detGraph d ErrType.X) (detBoundary d ErrType.X) (syndrome c)
      (fun K => predictedFlip K = obsFlip c)

/-- Logical failure of the greedy decoder on `c`: it is not the case that some greedy run exists and
every greedy run (every tie-breaking rule, every shortest-path choice) predicts the actual
logical flip. -/
def GreedyFails {d : ℕ} (c : Config d) : Prop :=
  ¬ ((∃ K, GreedyCorrection (detGraph d ErrType.X) (detBoundary d ErrType.X) (syndrome c) K) ∧
      ∀ K, GreedyCorrection (detGraph d ErrType.X) (detBoundary d ErrType.X) (syndrome c) K →
        predictedFlip K = obsFlip c)

/-- The logical error rate `p_L` of the UF decoder under the error distribution `μ`. -/
noncomputable def ufLogicalErrorRate {d : ℕ} (μ : PMF (Config d)) : ℝ≥0∞ :=
  μ.toOuterMeasure {c | UFFails c}

/-- The logical error rate `p_L` of the greedy decoder under the error distribution `μ`. -/
noncomputable def greedyLogicalErrorRate {d : ℕ} (μ : PMF (Config d)) : ℝ≥0∞ :=
  μ.toOuterMeasure {c | GreedyFails c}

/-- `T + S` for the UF decoder on configuration `c`: the number of growth steps until all clusters
are valid plus the largest number of vertices of a final cluster (`⊤` if the growth never stops). -/
noncomputable def ufWork {d : ℕ} (c : Config d) : ℝ≥0∞ :=
  ((ufSteps (detGraph d ErrType.X) (detBoundary d ErrType.X) (syndrome c) : ℕ∞) : ℝ≥0∞) +
    ((ufMaxClusterVertices (detGraph d ErrType.X) (detBoundary d ErrType.X) (syndrome c) : ℕ∞) : ℝ≥0∞)

/-- Average parallel runtime `E[P(T + S)]` of a UF implementation whose cost is bounded by the
polynomial `P` (nonnegative coefficients) in `T + S`. -/
noncomputable def ufAverageRuntime {d : ℕ} (μ : PMF (Config d)) (P : Polynomial ℝ≥0) : ℝ≥0∞ :=
  ∑' c, μ c * P.eval₂ ENNReal.ofNNRealHom (ufWork c)

end UFThreshold


