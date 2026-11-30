-- Prove2me | solution 1 for GlobalTheory.MainTermWeight.wtNonneg_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:37:17.394492+00:00
-- url     : https://prove2.me/submissions/92270b6f-1d66-499b-8ae3-a1c8ea54ec8a

import Mathlib
import Definitions.hex_46.hex_01.Def_Formalism_LocalToGlobal_CharacterGerms_LatticeInclusionFormsInjective
import Definitions.hex_7e.hex_fb.Def_Formalism_LocalToGlobal_CharacterGerms_CartesianBoundOnCurves
import Definitions.hex_4f.hex_de.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffIterateZero
import Definitions.hex_c0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TwoMulChainStartIndexAddOneOfOdd
import Definitions.hex_fe.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FactorizationLeFourFifteenths
import Definitions.hex_35.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightSubstNonneg
import Definitions.hex_16.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CoeffLeafGaugeSubMainTermEqZeroOnFirstAxisStatement
import Definitions.hex_d1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PderivLeafGaugeEqPairingAddIntegralStatement
import Definitions.hex_25.hex_32.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HPullWUpGTwoGroupEmbeddingEqRenameStatement
import Definitions.hex_a8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LinearSubstCoordinateWeightNonnegRadiusStatement
import Definitions.hex_e6.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_WeightGaugeSubMainTermLeaf
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_b2.hex_1b.Thm_GlobalTheory_MainTerm_Axis_VanishesOnFirstAxis_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds GlobalTheory.MainTerm Classical
open GlobalTheory GlobalTheory.MainTermWeight
open GlobalTheory.WeightSubst
variable {C : Type} [Field C]
namespace GlobalTheory.MainTermWeight
theorem _root_.solution (v : AddValuation C (WithTop ℝ)) {σ τ : Type} [Finite σ] (f : σ ↪ τ) (ρ : τ → ℝ)
    (r : ℝ) (hr : ∀ s, ρ (f s) = r) (F : MvPowerSeries σ C)
    (hF : ∀ μ : σ →₀ ℕ, ((-((μ.degree : ℝ) * r) : ℝ) : WithTop ℝ) ≤ v (MvPowerSeries.coeff μ F)) :
    WtNonneg v ρ (MvPowerSeries.rename f F) := by
  intro α
  by_cases h : α ∈ Set.range (Finsupp.mapDomain f)
  · obtain ⟨μ, rfl⟩ := h
    rw [← Finsupp.embDomain_eq_mapDomain, MvPowerSeries.coeff_embDomain_rename, Finsupp.sum_embDomain]
    convert hF μ using 2
    simp only [hr, Finsupp.sum, Finsupp.degree_apply]
    push_cast
    rw [Finset.sum_mul, zero_sub]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [MvPowerSeries.coeff_rename_eq_zero _ _ h]
    simp
end GlobalTheory.MainTermWeight
