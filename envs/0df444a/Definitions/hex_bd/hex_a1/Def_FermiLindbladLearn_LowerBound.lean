-- Prove2me | Definitions.hex_bd.hex_a1.Def_FermiLindbladLearn_LowerBound
-- name    : FermiLindbladLearn_LowerBound
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:29.754953+00:00
-- url     : https://prove2.me/theorems/bda10977-993f-5b1d-99c7-db57b674055a
-- title:
--   Adaptive protocols with fresh system–reference inputs, transcript laws, TV, $Q_{\mathrm{evol}}$, $T^{\max}_{\mathrm{evol}}$ (Appendix E)
-- statement:
--   The lower-bound protocol class of Appendix E. In sample $j$ the learner prepares an arbitrary fresh system–reference state (reference of any finite dimension), evolves the system for a time $0\le t_j\le t_{\max}$ chosen from the earlier outcomes, and performs an arbitrary joint measurement with outcomes in an arbitrary measurable space (a published quantum instrument with trivial output space). Protocols with at most $N$ samples are padded to exactly $N$ samples by zero-time samples. The module defines admissibility (density inputs, time window, measurability on history cylinders), the Born probability of a transcript event by nested integrals, the total variation distance of transcript laws (supremum over measurable decision rules), $Q_{\mathrm{evol}}=\sup\sum_j t_j^2$ and $T^{\max}_{\mathrm{evol}}=\sup\sum_j t_j$ over transcripts, and measurability of estimators.
--
--   **Formalization Note** No quantum memory is carried between samples (fresh inputs), which is why the published bounded-query `LindbladTolerant.Testing.Protocol` (which carries memory) is not reused.
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Appendix E, p. 44

import Mathlib
import Definitions.hex_c0.hex_20.Def_FermiLindbladLearn_Basic
import Definitions.hex_fd.hex_07.Def_LindbladTolerant_Testing_quantum_instruments

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder ENNReal

/-!
# Adaptive protocols with fresh system–reference inputs (Appendix E)

Möbus, Stilck França, Rouzé, arXiv:2610.00448v1, Appendix E (p. 44): in sample `j` the learner
prepares an arbitrary fresh system–reference state (reference of any finite dimension), evolves
the system for a chosen time `0 ≤ t_j ≤ t_max`, and makes an arbitrary joint measurement with
outcomes in an arbitrary measurable space; later choices may depend on all earlier outcomes. A
protocol with at most `N` samples is padded to exactly `N` samples with zero-time samples (as in
the proof of Lemma E.1). The joint measurements are published quantum instruments
(`LindbladTolerant.Testing.QuantumInstrument`) with trivial post-measurement space, i.e. POVMs
with measurable outcomes. No quantum memory is carried between samples (fresh inputs).
-/

noncomputable section

namespace FermiLindbladLearn

open MeasureTheory LindbladTolerant.Testing

/-- An adaptive protocol on `m` modes with `N` samples and outcomes in `Ω`: given the outcome
history `h`, the reference dimension, the fresh joint input state, the evolution time and the
joint measurement of the next sample. -/
structure FreshProtocol (m : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  /-- number of samples -/
  N : ℕ
  /-- reference dimension of the next sample -/
  refDim : List Ω → ℕ+
  /-- the fresh system–reference input state -/
  input : (h : List Ω) → Op (Fock m × Fin (refDim h))
  /-- the evolution time of the next sample -/
  time : List Ω → ℝ
  /-- the joint measurement (a POVM with measurable outcomes) -/
  meas : (h : List Ω) → QuantumInstrument (Fock m × Fin (refDim h)) (fun _ : Ω => Unit)

variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- Admissibility with maximal evolution time `t_max`: density-matrix inputs, times in
`[0, t_max]`, and measurable dependence on the history (on every finite history cylinder). -/
structure FreshProtocol.Admissible (p : FreshProtocol m Ω) (tmax : ℝ) : Prop where
  inputDensity : ∀ h, IsDensity (p.input h)
  timeRange : ∀ h, 0 ≤ p.time h ∧ p.time h ≤ tmax
  refMeasurable : ∀ r : ℕ, Measurable (fun h : Fin r → Ω => (p.refDim (List.ofFn h) : ℕ))
  timeMeasurable : ∀ r : ℕ, Measurable (fun h : Fin r → Ω => p.time (List.ofFn h))
  inputMeasurable : ∀ (r a b : ℕ) (i j : Fock m), Measurable (fun h : Fin r → Ω =>
    if ha : a < (p.refDim (List.ofFn h) : ℕ) then
      if hb : b < (p.refDim (List.ofFn h) : ℕ) then
        p.input (List.ofFn h) (i, ⟨a, ha⟩) (j, ⟨b, hb⟩) else 0 else 0)
  baseMeasurable : ∀ (r : ℕ) (s : Set Ω), MeasurableSet s →
    Measurable (fun h : Fin r → Ω => (p.meas (List.ofFn h)).base s)
  branchMeasurable : ∀ (r a b : ℕ) (i j : Fock m), Measurable (fun z : (Fin r → Ω) × Ω =>
    if ha : a < (p.refDim (List.ofFn z.1) : ℕ) then
      if hb : b < (p.refDim (List.ofFn z.1) : ℕ) then
        (p.meas (List.ofFn z.1)).branch z.2 ((), ()) ((i, ⟨a, ha⟩), (j, ⟨b, hb⟩)) else 0 else 0)

/-- A decision rule on transcripts is measurable on every finite history cylinder. -/
def DecMeasurable (dec : List Ω → Bool) : Prop :=
  ∀ r : ℕ, Measurable (fun h : Fin r → Ω => dec (List.ofFn h))

/-- The Born probability that the remaining `q` samples, after history `h`, produce a full
transcript accepted by `dec`, when the system evolves under `e^{tg}` (nested Born integrals of the
fresh samples). -/
def freshRun (p : FreshProtocol m Ω) (g : SOp m) (dec : List Ω → Bool) :
    ℕ → List Ω → ℝ≥0∞
  | 0, h => if dec h then 1 else 0
  | q + 1, h => ∫⁻ o, freshRun p g dec q (h ++ [o]) ∂
      (instrumentLaw (p.meas h) (tensorId (evolution g (p.time h)) (p.input h)))

/-- The probability that the transcript of `p` under the generator `g` is accepted by `dec`. -/
def freshProb (p : FreshProtocol m Ω) (g : SOp m) (dec : List Ω → Bool) : ℝ :=
  (freshRun p g dec p.N []).toReal

/-- The total variation distance of the transcript laws under `g` and `g'`. -/
def freshTV (p : FreshProtocol m Ω) (g g' : SOp m) : ℝ :=
  ⨆ dec : {dec : List Ω → Bool // DecMeasurable dec},
    |freshProb p g dec.1 - freshProb p g' dec.1|

/-- The worst-case quadratic exposure `Q_evol = sup_{transcripts} Σ_j t_j²` (Appendix E). -/
def Qevol (p : FreshProtocol m Ω) : ℝ :=
  ⨆ h : Fin p.N → Ω, ∑ j : Fin p.N, (p.time ((List.ofFn h).take j)) ^ 2

/-- The worst-case total evolution time `T^{max}_evol = sup_{transcripts} Σ_j t_j` (Appendix E). -/
def Tmaxevol (p : FreshProtocol m Ω) : ℝ :=
  ⨆ h : Fin p.N → Ω, ∑ j : Fin p.N, p.time ((List.ofFn h).take j)

/-- A superoperator-valued estimator is measurable on every history cylinder (entrywise). -/
def SupEstMeasurable (est : List Ω → SOp m) : Prop :=
  ∀ (r : ℕ) (ij rs : Fock m × Fock m), Measurable (fun h : Fin r → Ω => est (List.ofFn h) ij rs)

/-- A real-valued estimator is measurable on every history cylinder. -/
def RealEstMeasurable (est : List Ω → ℝ) : Prop :=
  ∀ r : ℕ, Measurable (fun h : Fin r → Ω => est (List.ofFn h))

end FermiLindbladLearn


