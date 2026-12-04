-- Prove2me | solution 1 for GlobalTheory.UnitFrameGen.eq_of_norm_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:48:15.988597+00:00
-- url     : https://prove2.me/submissions/9a259e3b-dce5-4f5a-bfe7-a9fac788c1da

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_b6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaPointsChangeLevelIsometryLinearMap
import Definitions.hex_61.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSecGeneratorFibre
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_UnitFramesGeneratorRatioModulusOne
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi MeasureTheory
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnitFrameGen
namespace GlobalTheory.UnitFrameGen
theorem _root_.solution {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ))
    (hΛ : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (ρ : (Fin g → ℂ) → ℂ) (hρ : Differentiable ℂ ρ)
    (hp : ∀ a ∈ Λ, ∀ z, ‖ρ (z + a)‖ = ‖ρ z‖) (z w : Fin g → ℂ) : ρ z = ρ w := by
  let b := Module.Basis.ofSpan hΛ.ge
  have hb : Set.range b ⊆ Λ := Module.Basis.ofSpan_subset _
  haveI := FiniteDimensional.fintypeBasisIndex b
  have hs : Submodule.span ℤ (Set.range b) ≤ Λ.toIntSubmodule := Submodule.span_le.2 hb
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin g → ℂ) (∑ i, ‖b i‖)).exists_bound_of_continuousOn
    hρ.continuous.continuousOn
  refine hρ.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩) z w
  rintro _ ⟨y, rfl⟩
  have h1 : y = ZSpan.fract b y + (ZSpan.floor b y : Fin g → ℂ) := by rw [ZSpan.fract_apply]; abel
  rw [h1, hp _ (hs (ZSpan.floor b y).2)]
  exact hC _ (mem_closedBall_zero_iff.2 (ZSpan.norm_fract_le b y))
end GlobalTheory.UnitFrameGen
