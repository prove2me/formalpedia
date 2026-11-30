-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_UnfoldingIntegral_iff_forall_69c65e6184a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:17.920781+00:00
-- url     : https://prove2.me/submissions/876297f5-ff64-48ce-b89e-f0f28b9e309f

import Mathlib
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_29.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnfoldingIntegral
import Definitions.hex_75.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDiscreteFundamentalDomain
import Definitions.hex_97.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PScalingLaw
import Definitions.hex_fb.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PDualIndexFinite
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Theorems.hex_ba.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_Unfolding_unfolding_exists_iff_forall_050bb3153e68

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
attribute [local instance] archMulAction
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
namespace UnfoldingIntegral
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W) :
    UnfoldingIntegral.Statement h v ↔
      ∀ (M : Majorant h v) (μ : Measure (archUnitary h v)) [μ.IsHaarMeasure] (D : ℕ)
        (La : AddSubgroup W) (x₀ : W), IsDIntegral h D La → x₀ ∈ La → x₀ ≠ 0 →
        h.toSesq x₀ x₀ = 0 → ∀ s : Set (archUnitary h v),
        IsFundamentalDomain (vecStabGroup h v La x₀) s μ →
        μ (s ∩ {g | M.len (invApply g (vecAt v x₀)) < 1}) < ⊤ ∧
        ∀ t : ℝ, 0 < t → μ (s ∩ {g | M.len (invApply g (vecAt v x₀)) < t}) =
          ENNReal.ofReal t ^ (2 * finrank ℚ F * (finrank E W - 1)) *
            μ (s ∩ {g | M.len (invApply g (vecAt v x₀)) < 1}) := by
  constructor
  · intro hA M μ _ D La x₀ hLa hx₀ hne hiso
    exact (unfolding_exists_iff_forall h v M μ D La x₀ hLa).1 (hA M μ D La x₀ hLa hx₀ hne hiso)
  · intro hB M μ _ D La x₀ hLa hx₀ hne hiso
    exact (unfolding_exists_iff_forall h v M μ D La x₀ hLa).2 (hB M μ D La x₀ hLa hx₀ hne hiso)
end UnfoldingIntegral
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison.Unfolding
