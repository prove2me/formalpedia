-- Prove2me | solution 1 for SheetDecomposition.contDiffAt_ballPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:57:00.427597+00:00
-- url     : https://prove2.me/submissions/247d57d8-b029-4787-9169-de92e8edc27f

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_87.hex_dc.Def_Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot
import Theorems.hex_cd.hex_aa.Thm_SheetDecomposition_contDiff_ballDet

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
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ENNReal ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
namespace SheetDecomposition
theorem _root_.solution (q : Ψ × Fin j × Fin j' ≃ Fin n) {t : Fin n → ℂ} (ht : t ∈ ballDom q) :
    ContDiffAt ℝ 2 (fun t' => ballPot q t' / 2) t := by
  refine ContDiffAt.div_const (ContDiffAt.neg (ContDiffAt.sum fun τ _ => ?_)) _
  refine ContDiffAt.log (Complex.reCLM.contDiff.comp (contDiff_ballDet q τ)).contDiffAt ?_
  exact (Complex.pos_iff.1 (ht τ).det_pos).1.ne'
end SheetDecomposition
