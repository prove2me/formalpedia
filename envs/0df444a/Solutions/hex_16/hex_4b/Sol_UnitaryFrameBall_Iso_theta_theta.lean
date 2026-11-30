-- Prove2me | solution 1 for UnitaryFrameBall.Iso.theta_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:27:43.805222+00:00
-- url     : https://prove2.me/submissions/c5e29908-896b-4590-b713-4b9bcbb2c4eb

import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_TraceVolumeDimensionStandard
import Theorems.hex_6c.hex_b2.Thm_UnitaryFrameBall_Iso_theta_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall UnitaryFrameBall.Iso
variable {ι : Type} {r : ℕ}
variable {e : ι → Fin r → ℂ}
namespace UnitaryFrameBall.Iso
theorem _root_.solution (he : ∀ i a, e i a = 1 ∨ e i a = -1) : theta he ∘ₗ theta he = LinearMap.id := by
  ext X i a c
  rw [LinearMap.comp_apply, theta_apply, theta_apply, LinearMap.id_apply]
  rcases he i a with h | h <;> rcases he i c with h' | h' <;> simp [h, h']
end UnitaryFrameBall.Iso
