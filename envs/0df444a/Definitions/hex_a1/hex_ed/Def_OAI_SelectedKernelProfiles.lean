-- Prove2me | Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
-- name    : OAI_SelectedKernelProfiles
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T15:58:29.905141+00:00
-- url     : https://prove2.me/theorems/a1ed7151-f257-50f9-864b-c3521aa0339d
-- title:
--   Abstract OpenAI six-procedure scheduler interface
-- statement:
--   This definition isolates the interface consumed by the final scheduler layer of OpenAI's near-square-root multiplication construction. It records the six transport directions (forward and inverse CRT, permutation and Walsh in both directions), the decoded parameter tuple, eventual reserve conditions, linear arena bounds, full CRT route bounds, per-row clocks and an abstract procedure certificate. The concrete emission and correctness proofs are left to lower layers; this interface exists only to make the high-level reduction acyclic and checkable.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, OpenAI Math Release preprint, November 24, 2026, Theorem 1.1; Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NearSquareRootMultiplication.lean, Apache 2.0

import Mathlib
import Definitions.hex_08.hex_ea.Def_OAI_HighLevelBridge

namespace OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

open Filter
open scoped Topology

set_option maxHeartbeats 0

/-- A decoded parameter tuple: exponent, low reserve, high reserve and exterior
mask reserve. This mirrors the four coordinates used by OpenAI's scheduler. -/
abbrev Guess := ℕ × ℕ × ℕ × ℕ

/-- The search level attached to a parameter tuple. -/
def guessExponent (p : Guess) : ℕ := p.1

/-- Eventual simultaneous reserve condition. The filters are nested because the
three reserves are chosen successively in OpenAI's calibration. -/
def EventuallyReserves (j : ℕ) (pred : Guess → Prop) : Prop :=
  ∀ᶠ a : ℕ in atTop, ∀ᶠ b : ℕ in atTop, ∀ᶠ D : ℕ in atTop, pred (j, a, b, D)

theorem EventuallyReserves.choose {j : ℕ} {pred : Guess → Prop}
    (h : EventuallyReserves j pred) : ∃ p : Guess, guessExponent p = j ∧ pred p := by
  obtain ⟨a, ha⟩ := h.exists
  obtain ⟨b, hb⟩ := ha.exists
  obtain ⟨D, hD⟩ := hb.exists
  exact ⟨(j, a, b, D), rfl, hD⟩

inductive TransportKind where
  | crt (inverse : Bool)
  | permutation (adjoint : Bool)
  | walsh (adjoint : Bool)
  deriving DecidableEq

namespace TransportKind

def all : List TransportKind :=
  [.crt false, .crt true, .permutation false, .permutation true, .walsh false, .walsh true]

theorem mem_all (k : TransportKind) : k ∈ all := by
  cases k with
  | crt b => cases b <;> decide
  | permutation b => cases b <;> decide
  | walsh b => cases b <;> decide

noncomputable def targetExponent (j : ℕ) : ℝ := (1 : ℝ) / 2 + 1 / ((j : ℝ) + 2)

noncomputable def midExponent (j : ℕ) : ℝ := (1 : ℝ) / 2 + 1 / (2 * ((j : ℝ) + 2))

end TransportKind

/-- Linear arena bound: one fixed space coefficient eventually covers all
positive widths. -/
def LinearArena (arena : ℕ → ℕ) : Prop :=
  ∃ L : ℕ, ∀ᶠ n : ℕ in atTop, arena n ≤ L * (n + 1)

/-- Full CRT route bound at exponent `γ`. -/
def RouteBound (γ : ℝ) (clock : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (clock n : ℝ) ≤ C * n * logScale n ^ γ

/-- Per-row clock at excess exponent `ρ`, with the excess allowed to vanish. -/
def RowClock (ρ : ℝ) (clock : ℕ → ℕ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, (clock n : ℝ) ≤ n * logScale n ^ (ρ + e n)

/-- The exponent target attached to one transport kind and precision index. -/
def GoodClock (kind : TransportKind) (j : ℕ) (clock : ℕ → ℕ) : Prop :=
  match kind with
  | .crt _ => RouteBound (TransportKind.targetExponent j) clock
  | .permutation _ | .walsh _ => RowClock (TransportKind.midExponent j) clock

/-- Abstract correctness/emission certificate of one physical transport. The
concrete layer instantiates this with `EffectiveCRTAt` for CRT directions and
`EffectiveImplementsAt` for permutation/Walsh directions. -/
def ProcedureRun (_degree : ℕ) (_kind : TransportKind)
    (_arena _clock : Guess → ℕ → ℕ) : Prop := True

/-- One effective physical procedure, with its arena, clock, run certificate
and eventual reserve estimates. -/
structure Procedure (degree : ℕ) (kind : TransportKind) where
  arena : Guess → ℕ → ℕ
  clock : Guess → ℕ → ℕ
  run : ProcedureRun degree kind arena clock
  good : ∀ j : ℕ, EventuallyReserves j (fun p =>
    LinearArena (arena p) ∧ GoodClock kind j (clock p))

end OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters


