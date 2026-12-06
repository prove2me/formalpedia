-- Prove2me | solution 1 for GlobalTheory.ThetaTraceBC.reps_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:25:37.241653+00:00
-- url     : https://prove2.me/submissions/4dc59cb4-757b-41c4-bee1-2093d630b6c2

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_52.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaTraceBaseChangeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.ThetaTraceBC
theorem solution {G G' : Type} [Group G] [Group G'] (u : G →* G') (hu : Function.Injective u) {C : Subgroup G}
    {C' : Subgroup G'} (h₁ : ∀ c, u c ∈ C' ↔ c ∈ C) (h₂ : ∀ c' ∈ C', ∃ c, u c = c') (p : ℕ) {n : ℕ} (r : Fin n → G) :
    IsRepsModTors C' p (fun i => u (r i)) ↔ IsRepsModTors C p r := by
  have e : ∀ a b : G, (u a * (u b)⁻¹) ^ p = 1 ↔ (a * b⁻¹) ^ p = 1 := fun a b => by
    rw [← map_inv, ← map_mul, ← map_pow, map_eq_one_iff u hu]
  refine and_congr (forall_congr' fun i => h₁ _) ⟨fun h c hc => ?_, fun h c' hc' => ?_⟩
  · simpa only [e] using h (u c) ((h₁ c).2 hc)
  · obtain ⟨c, rfl⟩ := h₂ c' hc'
    simpa only [e] using h c ((h₁ c).1 hc')
