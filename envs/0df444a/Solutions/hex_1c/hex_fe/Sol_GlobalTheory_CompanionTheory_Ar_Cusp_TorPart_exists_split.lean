-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.TorPart.exists_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:59:44.029911+00:00
-- url     : https://prove2.me/submissions/6d5b2952-be6c-46b0-853b-22a326ca0e44

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_ee.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentLatIndex
import Definitions.hex_48.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenLatticesDifferentStatementHoldsStatement
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
open NumberField GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open GroundTheory.Heights₂.Heights.LowerBoundFree
variable {E L V : Type} [Field E] [NumberField E] [Field L] [AddCommGroup V] [Module L V]
variable [Fintype (E →+* L)]
variable [CharZero L]
variable [NumberField L] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
omit [CharZero L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
theorem _root_.solution {V : Type} (hcard : Fintype.card (E →+* L) = Module.finrank ℚ E) (ι : L →+* ℂ) (σ : E →+* ℂ) :
    ∃ t : E →+* L, ι.comp t = σ := by
  have hbij : Function.Bijective (fun t : E →+* L => ι.comp t) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, ?_⟩
    · ext x
      exact ι.injective (DFunLike.congr_fun h x)
    · rw [hcard, NumberField.Embeddings.card]
  exact hbij.2 σ
end GlobalTheory.CompanionTheory.Ar.Cusp.TorPart
