-- Prove2me | solution 1 for WassermanFaust.IsBernoulli.mean_asym
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:10:38.303148+00:00
-- url     : https://prove2.me/submissions/f326a73c-88e3-4492-8f75-0c7c68a35d33

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli
import Theorems.hex_b1.hex_c3.Thm_HollandLeinhardt_measurableSet_subgraphClass
import Theorems.hex_51.hex_df.Thm_WassermanFaust_subgraphClass_pair
import Theorems.hex_56.hex_81.Thm_WassermanFaust_IsBernoulli_prob_dyad

section
open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

section Indicators

variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

omit hcls [MeasurableSpace Ω] in
lemma H_eq_sum (u : ι) :
    H k cls u = fun ω => ∑ K ∈ subsets V k, {ω | cls ω K = u}.indicator (1 : Ω → ℝ) ω := by
  classical
  ext ω
  simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole]

lemma integral_H [IsProbabilityMeasure μ] (u : ι) :
    μ[H k cls u] = ∑ K ∈ subsets V k, P μ cls K u := by
  rw [H_eq_sum, integral_finsetSum _ fun K _ =>
    ((integrable_const 1).indicator (hcls K u))]
  refine sum_congr rfl fun K _ => ?_
  rw [integral_indicator_one (hcls K u)]; rfl

end Indicators

end HollandLeinhardt
end

section
open Finset MeasureTheory ProbabilityTheory HollandLeinhardt

namespace WassermanFaust

section Homogeneous

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

end Homogeneous

variable {g : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma dyadProb_asym (p : ℝ) : dyadProb p dyadAsym = 2 * p * (1 - p) := by
  rw [dyadProb, show ({x | dyadOf x.1 x.2 = dyadAsym} : Finset (Bool × Bool)) =
    {(true, false), (false, true)} by decide]
  rw [sum_pair (by decide)]; simp; ring

variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}

/-- Every `2`-subset is a pair `{a, b}` with `a ≠ b`. -/
lemma exists_pair {K : Finset (Fin g)} (hK : K ∈ subsets (Fin g) 2) :
    ∃ a b, a ≠ b ∧ K = {a, b} :=
  card_eq_two.mp (mem_powersetCard.mp hK).2

lemma IsBernoulli.P_eq (hX : IsBernoulli μ X p) {K : Finset (Fin g)} (hK : K ∈ subsets (Fin g) 2)
    (u : IsoClass 2) : P μ (subgraphClass 2 X) K u = dyadProb p u := by
  obtain ⟨a, b, hab, rfl⟩ := exists_pair hK
  simp only [P, subgraphClass_pair X _ hab]
  exact hX.prob_dyad hab u

omit [IsProbabilityMeasure μ] in
lemma IsBernoulli.measurableSet (hX : IsBernoulli μ X p) (K : Finset (Fin g)) (u : IsoClass 2) :
    MeasurableSet {ω | subgraphClass 2 X ω K = u} :=
  measurableSet_subgraphClass hX.measurable K u

/-- `E(H_u) = C(g,2) P(u)` for each dyad type `u`. -/
theorem IsBernoulli.mean (hX : IsBernoulli μ X p) (u : IsoClass 2) :
    μ[H 2 (subgraphClass 2 X) u] = g.choose 2 * dyadProb p u := by
  rw [integral_H hX.measurableSet, sum_congr rfl fun K hK => hX.P_eq hK u, sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

end WassermanFaust
end

open Finset MeasureTheory ProbabilityTheory HollandLeinhardt
open WassermanFaust
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Fin g → Fin g → Bool} {p : ℝ}
theorem solution (hX : IsBernoulli μ X p) :
    μ[H 2 (subgraphClass 2 X) dyadAsym] = g.choose 2 * (2 * p * (1 - p)) := by
  rw [hX.mean, dyadProb_asym]
