-- Prove2me | Definitions.hex_66.hex_80.Def_NCInterfaces
-- name    : NCInterfaces
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:07:04.576491+00:00
-- url     : https://prove2.me/theorems/66807939-42c7-5609-a275-f820f931a099
-- title:
--   Oracle procedures, projection inputs and decoding probabilities
-- statement:
--   An oracle procedure reads estimates with a prescribed accuracy and must terminate for every legal sequence of answers. The decay problem receives a bipartite projection and a rate. The decoding probability optimizes over all input states and measurements for the prescribed number of messages. These definitions specify the inputs and quantifiers in the two computability problems.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Advances.Oracle.Model, Advances.Strong.Model, Advances.Strong.Problem, Advances.Decay.Projection.

import Definitions.hex_aa.hex_8a.Def_NCOverlap

/- Advances.Oracle.Model -/
section
/-!
# Oracle procedures for the two consequences in Section I

An oracle run below uses one query at stage k. Query selection can be fixed
before any answers arrive. Termination must hold for every valid sequence,
even if two occurrences of the same query receive different answers.
-/

namespace Noncomputability.Advances
open Nat.Partrec

/-- Ask the halting oracle about the programs indexed by j = 0, 1, ...
and stop at the first occurrence of the specified bit. Return k/(n+1)
where k is the stopping index. The numerator and denominator are integers. -/
def HaltingApproximates (F : Channel → ℝ) : Prop :=
  ∃ ask : MatrixCode × ℕ × ℕ → Code, Computable ask ∧
    ∃ stopBit : Bool, ∀ s T, Encodes s T → ∀ n : ℕ, ∃ k : ℕ,
      (∀ j < k, ¬ ((ask (s,n,j) |>.eval 0).Dom ↔ stopBit = true)) ∧
      ((ask (s,n,k) |>.eval 0).Dom ↔ stopBit = true) ∧
      |(k : ℝ) / (n + 1) - F T| ≤ 1 / ((n : ℝ) + 1)

/-- A computable list of matrix queries and a computable stopping rule
decide halting using an oracle of fixed accuracy. Only the Choi code is
sent to the oracle. The family M certifies that the queries are legal. -/
def EstimatesDecideHalting (F : Channel → ℝ) (P : Channel → Prop) (ε : ℚ) : Prop :=
  ∃ (M : Stage → Channel) (ask : Stage → MatrixCode)
      (step : Stage × Fraction → Option Bool),
    Computable ask ∧ Computable step ∧
    (∀ i, Encodes (ask i) (M i) ∧ P (M i)) ∧
    ∀ (c : Code) (a : ℕ → Fraction), (∀ k, |(a k).val - F (M (c,k))| ≤ (ε : ℝ)) →
      (∃ k b, step ((c,k),a k) = some b) ∧
      ∀ k b, step ((c,k),a k) = some b → (b = true ↔ (c.eval 0).Dom)

/-- Truthful threshold answers, including equality. The first direction
recognizes the cut uniformly in the rational threshold. The second uses
only queries along a computably generated list of actual channels.
A negative oracle answer certifies nonhalting. Run the input program
in parallel to decide halting. -/
def CutDegree (R : Channel → ℝ → Prop) (P : Channel → Prop) : Prop :=
  (∃ p : MatrixCode × Fraction → Prop, REPred p ∧
    ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ R T r.val) ∧
  ∃ (M : Stage → Channel) (ask : Stage → MatrixCode × Fraction),
    Computable ask ∧ (∀ i, Encodes (ask i).1 (M i) ∧ P (M i)) ∧
    ∀ c : Code, ¬(c.eval 0).Dom ↔ ∃ k, ¬ R (M (c,k)) (ask (c,k)).2.val

end Noncomputability.Advances
end

/- Advances.Strong.Model -/
section
/-!
# Decoding equiprobable messages

An encoder may choose any state on all input registers of the block.
The decoder consists of positive effects summing to the identity.
Each block with index `n` uses the original channel `n + 1` times.
-/

noncomputable section
namespace Noncomputability.Advances.Strong

open Nonadditivity Entropy Channels RegularizedHolevo
open Filter Topology
open scoped ComplexOrder

/-- Optimal average success with a complete measurement. -/
def success {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] [Fintype K] (N : KrausChannel I O K) (m : ℕ) : ℝ :=
  sSup {p | ∃ (ρ : Fin m → DensityMatrix I) (E : Fin m → Matrix O O ℂ),
    (∀ i, (E i).PosSemidef) ∧ (∑ i, E i = 1) ∧
    p = (∑ i, ((N.output (ρ i)).matrix * E i).trace.re) / (m : ℝ)}

def count (r : ℝ) (n : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((↑(n + 1 : ℕ) : ℝ) * r)⌉₊

def block (T : Channel) (r : ℝ) (n : ℕ) : ℝ :=
  success (positiveTensorPower T.kraus n) (count r n)

/-- The decay exponent is measured in bits per channel use. -/
def HasExponent (T : Channel) (r e : ℝ) : Prop :=
  Tendsto (fun n => -Scalar.log2 (block T r n) / ↑(n + 1 : ℕ)) atTop (𝓝 e)

end Noncomputability.Advances.Strong
end
end

/- Advances.Strong.Problem -/
section
/-! A partial estimator is constrained only on valid real rational
channels at rational rates strictly above classical capacity and with
a well-defined operational exponent. -/
namespace Noncomputability.Advances.Strong

def EstimatesExponent (ε : ℝ) : Prop :=
  ∃ f : MatrixCode × Fraction →. Fraction, Partrec f ∧
    ∀ (s : MatrixCode) T, Encodes s T → ∀ (r : Fraction) (e : ℝ),
      T.C < r.val → HasExponent T r.val e →
        ∃ x ∈ f (s,r), |x.val - e| ≤ ε

end Noncomputability.Advances.Strong
end

/- Advances.Decay.Projection -/
section
/-! # The finite input for exponential decay

The table gives the projector itself in the specified product basis.
A trial vector may entangle all uses. Its matrix rank is taken across
the two groups of registers.
-/
noncomputable section
namespace Noncomputability.Advances
open scoped Matrix

abbrev Bipartite (d e : ℕ) := Matrix (Fin d × Fin e) (Fin d × Fin e) ℂ
variable {d e : ℕ}

def ProjectionInput (z : MatrixCode) (P : Bipartite d e) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧
  ∃ a : Fin d → Fin e → Fin d → Fin e → Fraction,
    z = (d, e, List.ofFn fun i => List.ofFn fun x =>
      List.ofFn fun j => List.ofFn fun y => a i x j y) ∧
    ∀ i x j y, P (i,x) (j,y) = ((a i x j y).rat : ℂ)

/-- Test the same base at every positive length. -/
def UniformBound (P : Bipartite d e) (R b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ (n : ℕ) (y : PairWords (Fin d) (Fin e) (n+1) → ℂ),
    ∑ i, Complex.normSq (y i) = 1 →
    (Matrix.of fun i j => y (i,j)).rank ≤ rankBudget R n →
    ∑ i, Complex.normSq ((wordMatrix (fun _ => P) *ᵥ y) i) ≤ b^(n+1)

def projectionBase (P : Bipartite d e) (R : ℝ) : ℝ := sInf {b | UniformBound P R b}

/-- Recognition is required on every valid encoding, with no termination
condition on malformed inputs. -/
def RecognizesBase (test : ℝ → Prop) : Prop :=
  ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
    ∀ {d e : ℕ} (z : MatrixCode) (P : Bipartite d e), ProjectionInput z P →
      ∀ r : Fraction, 0 ≤ r.val → (p (z,r) ↔ test (projectionBase P r.val))

def EstimatesBase (ε : ℝ) : Prop :=
  ∃ f : MatrixCode × Fraction →. Fraction, Partrec f ∧
    ∀ {d e : ℕ} (z : MatrixCode) (P : Bipartite d e), ProjectionInput z P →
      ∀ r : Fraction, 0 ≤ r.val → ∃ x ∈ f (z,r), |x.val - projectionBase P r.val| ≤ ε

end Noncomputability.Advances
end
end

/- Advances.Decay.Asymptotic -/
section
/-! # Separating exponential decay from overlap tending to one -/
noncomputable section
namespace Noncomputability.Advances
open Filter Topology
open scoped Matrix

/-- Overlap arbitrarily close to one at every sufficiently large length. -/
def FullOverlap {d e : ℕ} (P : Bipartite d e) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ y : PairWords (Fin d) (Fin e) (n+1) → ℂ,
      ∑ i, Complex.normSq (y i) = 1 ∧
      (Matrix.of fun i j => y (i,j)).rank ≤ rankBudget R n ∧
      1 - ε < ∑ i, Complex.normSq ((wordMatrix (fun _ => P) *ᵥ y) i)

/-- The detector may behave arbitrarily when neither promise holds. -/
def SeparatesOverlap : Prop :=
  ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
    ∀ {d e : ℕ} (z : MatrixCode) (P : Bipartite d e), ProjectionInput z P →
      ∀ r : Fraction, 0 ≤ r.val →
        (projectionBase P r.val < 1 → p (z,r)) ∧ (FullOverlap P r.val → ¬p (z,r))

end Noncomputability.Advances
end
end


