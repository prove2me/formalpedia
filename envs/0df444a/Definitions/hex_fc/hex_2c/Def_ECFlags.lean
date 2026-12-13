-- Prove2me | Definitions.hex_fc.hex_2c.Def_ECFlags
-- name    : ECFlags
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:29:52.622512+00:00
-- url     : https://prove2.me/theorems/fc2cdfb2-7c3c-5c38-ae13-3c739c676944
-- title:
--   Classical flags on a bipartite state and successive binary readings
-- statement:
--   A bit held by Alice labels two states on the same bipartite space. The definitions specify the flagged mixture, the posterior state for a classical response, the cost saving of two states, and a schedule of binary readings with prescribed gains on both branches.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include EntanglementCost.Flags, EntanglementCost.Bit, EntanglementCost.Profile, EntanglementCost.Experiments, EntanglementCost.Readouts.

import Definitions.hex_11.hex_ff.Def_ECStates
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/- EntanglementCost.Flags -/
section
/-! A binary mixture and a classical register held by Alice. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

def half (ρ σ : DensityMatrix I) : DensityMatrix I :=
  DensityMatrix.mixture (fun _ : Bool => 1/2) (fun _ => by norm_num)
    (by norm_num [Fintype.sum_bool]) (fun i => if i then σ else ρ)

/-- Bob's extra register has dimension one. -/
def tag (b : Bool) : DensityMatrix (Bool × Unit) :=
  pureState (fun i => if b = i.1 then 1 else 0)
    (by rw [Fintype.sum_prod_type, Fintype.sum_bool]; cases b <;> simp)

/-- Equation (9) uses a local flag at Alice, with no copy at Bob. -/
def flagged (ρ σ : DensityMatrix (A × B)) : DensityMatrix ((Bool × A) × (Unit × B)) :=
  half (joint (tag false) ρ) (joint (tag true) σ)

end EntanglementCost
end
end

/- EntanglementCost.Bit -/
section
/-! Both alternatives use exactly the same bipartite space. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy

structure BitState where
  A : Type
  B : Type
  [fa : Fintype A]
  [da : DecidableEq A]
  [fb : Fintype B]
  [db : DecidableEq B]
  left : DensityMatrix (A × B)
  right : DensityMatrix (A × B)

attribute [instance] BitState.fa BitState.fb BitState.da BitState.db

def BitState.input (ω : BitState) := flagged ω.left ω.right

def BitState.dim (ω : BitState) : ℕ := 2 * Fintype.card (ω.A × ω.B)

end EntanglementCost
end
end

/- EntanglementCost.Profile -/
section
/-! Cost of a biased local flag. The values outside [0,1] extend the endpoints. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Set

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I]

def binaryMix (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ρ σ : DensityMatrix I) : DensityMatrix I :=
  DensityMatrix.mixture (fun b : Bool => if b then t else 1-t)
    (fun b => by cases b; exact sub_nonneg.mpr ht.2; exact ht.1)
    (by simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]; ring)
    (fun i => if i then σ else ρ)

def flaggedAt (ρ σ : DensityMatrix (A × B)) (t : ℝ) : DensityMatrix ((Bool × A) × (Unit × B)) :=
  binaryMix (max 0 (min 1 t)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    (joint (tag false) ρ) (joint (tag true) σ)

def profile (ρ σ : DensityMatrix (A × B)) (t : ℝ) := cost (flaggedAt ρ σ t)

end EntanglementCost
end
end

/- EntanglementCost.Experiments -/
section
/-! Classical likelihoods, posteriors and the saving from joint preparation. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy

def saving (ρ σ : PairState) :=
  cost ρ.state + cost σ.state - cost (joint ρ.state σ.state)

def BitState.posterior (ω : BitState) (s : ℝ) := flaggedAt ω.left ω.right s

/-- p and q are the likelihoods of one reported outcome, given 0 and 1.
The prior is fair. Zero-probability outcomes carry zero weight. -/
def BitState.conditioned (ω : BitState) (p q : ℝ) := ω.posterior (q/(p+q))

end EntanglementCost
end
end

/- EntanglementCost.Readouts -/
section
/-!
# Classical readouts of a bit

The two rows of a binary stochastic matrix specify the probability of
reporting the right outcome given flag 0 or flag 1. These four joint
probability equations encode the two posteriors without division.
-/

namespace EntanglementCost
open Set

def Readout (t u v : ℝ) : Prop :=
  ∃ q r₀ r₁ : ℝ, q ∈ Ioo (0 : ℝ) 1 ∧ r₀ ∈ Icc (0 : ℝ) 1 ∧ r₁ ∈ Icc (0 : ℝ) 1 ∧
    (1-t)*r₀ = q*(1-v) ∧ t*r₁ = q*v ∧
    (1-t)*(1-r₀) = (1-q)*(1-u) ∧ t*(1-r₁) = (1-q)*u

/-- At each step the same pair of posteriors works for either previous
outcome. The stochastic matrix may depend on the current posterior. -/
def Schedule (f : ℝ → ℝ) (a b : ℝ) : List ℝ → Prop
  | [] => a = 0 ∧ b = 1
  | g :: gs => ∃ u v : ℝ, 0 ≤ u ∧ u < a ∧ b < v ∧ v ≤ 1 ∧
      (∀ t : ℝ, t = a ∨ t = b →
        Readout t u v ∧ f u - f t = g ∧ f v - f t = g) ∧ Schedule f u v gs

end EntanglementCost
end


