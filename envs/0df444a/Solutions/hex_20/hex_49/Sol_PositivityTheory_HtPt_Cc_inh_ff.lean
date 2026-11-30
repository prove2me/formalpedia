-- Prove2me | solution 1 for PositivityTheory.HtPt.Cc.inh_ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:42:12.301518+00:00
-- url     : https://prove2.me/submissions/ba6a0883-c049-436d-9fd0-d9f509f8ad76

import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_23.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_InhConj
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsIso_refl
import Theorems.hex_c6.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_refl
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_25.hex_91.Thm_GroundTheory_FunctionField_Place_valuation_eq_exp_neg_ord
import Theorems.hex_77.hex_9c.Thm_GroundTheory_FunctionField_divisor_eq_zero_of_isAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
namespace PositivityTheory.HtPt.Cc
private theorem place_nonempty_of_isFunctionField (k K : Type) [Field k] [Field K] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K] : Nonempty (GroundTheory.FunctionField.Place k K) := by
  obtain ⟨t, ht, -⟩ := GroundTheory.FunctionField.IsFunctionField.exists_transcendental_finiteDimensional (k := k) (K := K)
  have hR : IsIntegrallyClosedIn (integralClosure k K).toSubring K := by infer_instance
  have htR : t ∉ (integralClosure k K).toSubring := fun h => ht (IsIntegral.isAlgebraic h)
  obtain ⟨V, hV, htV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn htR
  exact ⟨⟨V, fun h => htV (h ▸ trivial), fun c => hV (isIntegral_algebraMap (x := c))⟩⟩
end PositivityTheory.HtPt.Cc
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cc
namespace PositivityTheory.HtPt.Cc
theorem _root_.solution : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [GroundTheory.FunctionField.IsFunctionField k K], ∃ C : ACurve K, IsFFCurve k C ∧ Nonempty C.I ∧ ∀ i (x : K), IsAlgebraic k x → C.v i x ≤ 1 := by
  intro k K _ _ _ _
  refine ⟨ffCurve k K, ⟨Equiv.refl _, fun i => ⟨rfl, rfl⟩⟩, place_nonempty_of_isFunctionField k K, ?_⟩
  intro i x hx
  obtain ⟨v, rfl⟩ : ∃ v : GroundTheory.FunctionField.Place k K, v = i := ⟨i, rfl⟩
  show v.valuation x ≤ 1
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  · have hd := GroundTheory.FunctionField.divisor_eq_zero_of_isAlgebraic hx h0
    have ho : v.ord x = 0 := by
      have e := GroundTheory.FunctionField.divisor_apply (k := k) x v
      rw [hd] at e
      exact e.symm
    rw [v.valuation_eq_exp_neg_ord h0, ho]
    simp
end PositivityTheory.HtPt.Cc
