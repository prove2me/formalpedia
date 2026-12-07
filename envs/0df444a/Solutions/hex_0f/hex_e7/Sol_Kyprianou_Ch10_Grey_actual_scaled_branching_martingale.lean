-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_scaled_branching_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:47:58.739837+00:00
-- url     : https://prove2.me/submissions/4b4b8a77-84a0-4249-85df-ff53dbb48fa4

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_7f.hex_a9.Thm_Kyprianou_Ch10_Grey_population_conditional_first_moment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Martingale.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x : Time) (hx : 0 < x) :
    ∃ F : Filtration Time m, (∀ t, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  obtain ⟨hmono,hle,hcoord⟩ := population_natural_past Y
  let F : Filtration Time m := ⟨naturalPast Y,hmono,hle⟩
  let M := fun (t : Time) (w : Ω) => Real.exp (ρ*(t : ℝ)) * (Y.process t w).toReal
  have hI (t : Time) : Integrable (M t) P :=
    ((actual_population_first_moment Y T hT hk ρ hρ hn x t hx).1).const_mul _
  have had : StronglyAdapted F M := by
    intro t
    exact ((hcoord t t le_rfl).ennreal_toReal.const_mul (Real.exp (ρ*(t : ℝ)))).stronglyMeasurable
  refine ⟨F,fun _ => rfl,had,?_⟩
  intro s u hsu
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hI u)
    (fun _ _ _ => (hI s).integrableOn) ?_ (had s).aestronglyMeasurable
  intro A hA _
  let t := u-s
  have e : s+t = u := add_tsub_cancel_of_le hsu
  have hC := population_conditional_first_moment Y T hB hM hT hk ρ hρ hn x s t hx A hA
  rw [e] at hC
  dsimp [M]
  rw [integral_const_mul,integral_const_mul,hC,← mul_assoc,← Real.exp_add]
  congr 2
  push_cast [show u = s+t from e.symm]
  ring
