-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_proof_4c70418b873d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:13.892716+00:00
-- url     : https://prove2.me/submissions/127b5b4d-340d-4229-b335-c3dec2f4cf71

import Mathlib
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_08.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanSectionPairing
import Definitions.hex_46.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
import Theorems.hex_9c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanIntegrable_bergman_eq_sum_920a499c1a87
import Theorems.hex_1a.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_continuous_a4e05b17c451


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M SectionPairing
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanIntegrable
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
variable (V : Submodule ℂ (Fin A.n → X → ℂ))
variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (W : Weight L) (dV : SmoothVolume A) (n : ℕ)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanIntegrable
theorem _root_.solution : BergmanIntegrable.Statement := by
  intro D X _ _ _ _ _ A L W dV n V _ hV
  obtain ⟨m, u, hu, h⟩ := bergman_eq_sum V W dV n hV
  have := dV.isProb
  have hc : Continuous (bergman W dV V n) := by
    rw [show bergman W dV V n = fun x ↦ ∑ i, ptNormSq W n (u i) x from funext h]
    exact continuous_finsetSum _ fun i _ ↦ ptNormSq_continuous W n (hV (hu i))
  exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanIntegrable
