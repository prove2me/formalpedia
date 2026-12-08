-- Prove2me | Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols
-- name    : CovariantLearning_Protocols
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:46.54848+00:00
-- url     : https://prove2.me/theorems/a5560bb6-de39-535d-8956-1b549e03dc6e
-- title:
--   Collective state protocols and N_F(ε,η), parallel protocols, sequential n-query strategies (quantum combs)
-- statement:
--   # Learning protocols: collective state protocols, parallel and sequential channel protocols
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 4.3 (p. 21, definition of
--   `N_F(ε, η)`), Sec. 5.1 (p. 25, parallel protocols), Sec. 5.3 (p. 41, "a quantum circuit using `n`
--   queries"), Appendix B (p. 63, quantum testers [CDP09]), Appendix D (p. 82, "the same `n`-slot
--   quantum comb").
--
--   Conventions.
--   * A collective protocol on `n` copies of `ρ` is a measurement (`Meas`) on `ρ^{⊗n}` whose outcomes
--     are operators; it outputs density operators (no mass outside the density operators).
--   * A parallel protocol with `n` queries to a channel `Λ : L(ℂ^ι) → L(ℂ^κ)`: a density operator
--     `σ` on `(ℂ^ι)^{⊗n} ⊗ ℂ^r` (`r`-dimensional ancilla), the channel `Λ^{⊗n} ⊗ id`, and a measurement
--     on `(ℂ^κ)^{⊗n} ⊗ ℂ^r`.
--   * The most general `n`-query learner ("a quantum circuit using `n` queries", an `n`-slot quantum
--     comb followed by a measurement): an initial state on `ℂ^ι ⊗ ℂ^r`, and for every round `i < n` the
--     query `Λ ⊗ id` followed by a channel `ℂ^κ ⊗ ℂ^r → ℂ^ι ⊗ ℂ^r`, then a measurement on
--     `ℂ^ι ⊗ ℂ^r`. The memory dimension `r` is arbitrary; every comb with finite memories is of this
--     form for `r` large enough.
--   * Estimates of channels are reported by their Choi operators (`choiToMap` recovers the map).
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 4.3 (p. 21), Sec. 5.1 (p. 25), Sec. 5.3 (p. 41), Appendix B (p. 63), Appendix D (p. 82)

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Learning protocols: collective state protocols, parallel and sequential channel protocols

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 4.3 (p. 21, definition of
`N_F(ε, η)`), Sec. 5.1 (p. 25, parallel protocols), Sec. 5.3 (p. 41, "a quantum circuit using `n`
queries"), Appendix B (p. 63, quantum testers [CDP09]), Appendix D (p. 82, "the same `n`-slot
quantum comb").

Conventions.
* A collective protocol on `n` copies of `ρ` is a measurement (`Meas`) on `ρ^{⊗n}` whose outcomes
  are operators; it outputs density operators (no mass outside the density operators).
* A parallel protocol with `n` queries to a channel `Λ : L(ℂ^ι) → L(ℂ^κ)`: a density operator
  `σ` on `(ℂ^ι)^{⊗n} ⊗ ℂ^r` (`r`-dimensional ancilla), the channel `Λ^{⊗n} ⊗ id`, and a measurement
  on `(ℂ^κ)^{⊗n} ⊗ ℂ^r`.
* The most general `n`-query learner ("a quantum circuit using `n` queries", an `n`-slot quantum
  comb followed by a measurement): an initial state on `ℂ^ι ⊗ ℂ^r`, and for every round `i < n` the
  query `Λ ⊗ id` followed by a channel `ℂ^κ ⊗ ℂ^r → ℂ^ι ⊗ ℂ^r`, then a measurement on
  `ℂ^ι ⊗ ℂ^r`. The memory dimension `r` is arbitrary; every comb with finite memories is of this
  form for `r` large enough.
* Estimates of channels are reported by their Choi operators (`choiToMap` recovers the map).
-/

namespace CovariantLearning

open MeasureTheory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A collective protocol on `n` copies with operator-valued estimates. -/
abbrev StateProtocol (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  Meas (Fin n → ι) (Matrix ι ι ℂ)

/-- The protocol `M` returns density operators on every input `ρ^{⊗n}`, `ρ ∈ F`. -/
def OutputsDensity {n : ℕ} (M : StateProtocol ι n) (F : Set (Matrix ι ι ℂ)) : Prop :=
  ∀ ρ ∈ F, M.law (tpow n ρ) {σ | ¬ IsDensity σ} = 0

/-- The protocol `M` learns every `ρ ∈ F` within trace distance `ε` with failure probability at
most `η`: `Prob_ρ[d_tr(ρ, ρ̂) > ε] ≤ η`. -/
def LearnsStates {n : ℕ} (M : StateProtocol ι n) (F : Set (Matrix ι ι ℂ)) (ε η : ℝ) : Prop :=
  ∀ ρ ∈ F, M.law (tpow n ρ) {σ | ε < trDist ρ σ} ≤ ENNReal.ofReal η

/-- The copy complexity `N_F(ε, η)` (Sec. 4.3): the least `n` such that some collective protocol on
`n` copies, with arbitrary density-operator estimates, learns every `ρ ∈ F` within trace distance
`ε` with failure probability at most `η`. -/
def copyComplexity (F : Set (Matrix ι ι ℂ)) (ε η : ℝ) : ℕ :=
  sInf {n | ∃ M : StateProtocol ι n, OutputsDensity M F ∧ LearnsStates M F ε η}

/-- A parallel protocol with `n` queries to an unknown map `L(ℂ^ι) → L(ℂ^κ)`, an `r`-dimensional
ancilla, and outcomes in `Ω`. -/
structure ParProtocol (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (n r : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- The probe state on `(ℂ^ι)^{⊗n} ⊗ ℂ^r`. -/
  probe : Matrix ((Fin n → ι) × Fin r) ((Fin n → ι) × Fin r) ℂ
  probe_density : IsDensity probe
  /-- The final measurement. -/
  meas : Meas ((Fin n → κ) × Fin r) Ω

/-- The outcome law of a parallel protocol when the unknown map is `Λ`. -/
def ParProtocol.law {n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : ParProtocol ι κ n r Ω)
    (Λ : LMap ι κ) : Measure Ω :=
  P.meas.law (tensorIdRight (R := Fin r) (tensorPowMap n Λ) P.probe)

/-- A sequential (adaptive) strategy with `n` queries: an `n`-slot quantum comb with memory
`ℂ^r`, followed by a measurement with outcomes in `Ω`. -/
structure SeqStrategy (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (n r : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  /-- Initial state on `ℂ^ι ⊗ ℂ^r`. -/
  init : Matrix (ι × Fin r) (ι × Fin r) ℂ
  init_density : IsDensity init
  /-- The channel applied after the `i`-th query. -/
  mid : Fin n → LMap (κ × Fin r) (ι × Fin r)
  mid_cptp : ∀ i, IsCPTP (mid i)
  /-- The final measurement. -/
  meas : Meas (ι × Fin r) Ω

/-- The state of a sequential strategy after its `n` rounds, when the unknown map is `Λ`. -/
def SeqStrategy.finalState {n r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : SeqStrategy ι κ n r Ω) (Λ : LMap ι κ) : Matrix (ι × Fin r) (ι × Fin r) ℂ :=
  (List.finRange n).foldl (fun st i => S.mid i (tensorIdRight (R := Fin r) Λ st)) S.init

/-- The outcome law of a sequential strategy when the unknown map is `Λ`. -/
def SeqStrategy.law {n r : ℕ} {Ω : Type*} [MeasurableSpace Ω] (S : SeqStrategy ι κ n r Ω)
    (Λ : LMap ι κ) : Measure Ω :=
  S.meas.law (S.finalState Λ)

/-- The Choi operator `J` is that of a channel. -/
def IsChoiOfChannel (J : Matrix (ι × κ) (ι × κ) ℂ) : Prop := IsCPTP (choiToMap J)

end CovariantLearning


