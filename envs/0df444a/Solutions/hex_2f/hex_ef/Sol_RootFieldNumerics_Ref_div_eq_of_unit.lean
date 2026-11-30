-- Prove2me | solution 1 for RootFieldNumerics.Ref.div_eq_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:52:28.34915+00:00
-- url     : https://prove2.me/submissions/f5e4ce87-589e-47bd-85cd-9f1af250193f

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_67.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembership
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_d5.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_DivCycleEqZeroOfNotMemZ
import Theorems.hex_1b.hex_09.Thm_RootFieldNumerics_Ref_divCycle_applyZ
import Theorems.hex_c6.hex_79.Thm_RootFieldNumerics_Ref_divCycle_eq_zero_of_not_memZ
import Theorems.hex_f2.hex_a7.Thm_RootFieldNumerics_Ref_divCycle_mulZ
import Theorems.hex_0f.hex_5a.Thm_RootFieldNumerics_Ref_divCycle_congrZ
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
namespace RootFieldNumerics.Ref
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)}
    (hP : P.IsPrime) {f g : MRing ι} (hfP : f ∉ P) (hgP : g ∉ P)
    (h : ∀ W : Ideal (MRing ι), W.IsPrime → P ≤ W → IsRelevant W → ∃ u v : MRing ι, u ∉ W ∧ v ∉ W ∧ u * f - v * g ∈ P) :
    divCycle P f = divCycle P g := by
  classical
  ext W
  by_cases hW : W ∈ divSupp P f ∨ W ∈ divSupp P g
  · have hW' : W.IsPrime ∧ P ≤ W ∧ IsRelevant W := by
      rcases hW with hW | hW <;> exact ⟨hW.1.1.1, le_sup_left.trans hW.1.1.2, hW.2⟩
    obtain ⟨u, v, hu, hv, huv⟩ := h W hW'.1 hW'.2.1 hW'.2.2
    have := divCycle_congrZ huv W
    rwa [divCycle_mulZ hP (fun h => hu (hW'.2.1 h)) hfP, divCycle_mulZ hP (fun h => hv (hW'.2.1 h)) hgP,
      divCycle_eq_zero_of_not_memZ hu, divCycle_eq_zero_of_not_memZ hv, zero_add, zero_add] at this
  · rw [divCycle_applyZ, divCycle_applyZ, if_neg fun h => hW (Or.inl h), if_neg fun h => hW (Or.inr h)]
end RootFieldNumerics.Ref
