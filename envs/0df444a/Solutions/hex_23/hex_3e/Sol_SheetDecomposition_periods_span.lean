-- Prove2me | solution 1 for SheetDecomposition.periods_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:50:04.298064+00:00
-- url     : https://prove2.me/submissions/58b2c253-beef-4e64-89c8-8f46a6178eae

import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_a3.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamily
import Definitions.hex_fa.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsometryPreservesHermitianAndAction
import Definitions.hex_53.hex_50.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInjA
import Theorems.hex_87.hex_6f.Thm_SheetDecomposition_periods_li
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace SheetDecomposition
theorem _root_.solution (R : RiemLat E g Λ) : Submodule.span ℝ (Set.range R.P) = ⊤ := by
  have := R.free
  have := R.fin
  let b := Module.finBasisOfFinrankEq ℤ Λ R.rank
  have h := (periods_li R b).span_eq_top_of_card_eq_finrank' (by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm])
  refine top_le_iff.1 (h ▸ Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨_, rfl⟩
end SheetDecomposition
