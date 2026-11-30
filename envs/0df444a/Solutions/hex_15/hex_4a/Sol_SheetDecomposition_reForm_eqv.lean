-- Prove2me | solution 1 for SheetDecomposition.reForm_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:55:41.911129+00:00
-- url     : https://prove2.me/submissions/b8c28fe1-d10f-4b47-8dfc-46b0a2de6c54

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Theorems.hex_53.hex_b4.Thm_SheetDecomposition_reForm_apply
import Theorems.hex_23.hex_3e.Thm_SheetDecomposition_periods_span
import Theorems.hex_ab.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PeriodIso_isometry_of_periods


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace SheetDecomposition
theorem _root_.solution {R R' : RiemLat E g Λ} {γ : Λ ≃ₗ[𝓞 E] Λ} (hf : ∀ x y, R'.form (γ x) (γ y) = R.form x y)
    (h : R.EqvBy R' γ) (x y : Λ) : reForm R' (γ x) (γ y) = reForm R x y := by
  obtain ⟨φ, hφ⟩ := h
  rw [reForm_apply, reForm_apply, hφ, hφ, PeriodIso.isometry_of_periods R R' (periods_span R) γ φ hf hφ]
end SheetDecomposition
