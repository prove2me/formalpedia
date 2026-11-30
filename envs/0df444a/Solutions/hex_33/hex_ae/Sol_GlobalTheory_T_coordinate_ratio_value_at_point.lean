-- Prove2me | solution 1 for GlobalTheory.T.coordinate_ratio_value_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:06:20.242301+00:00
-- url     : https://prove2.me/submissions/d7e57ca3-9ec0-4bea-9967-81fbff71f9c2

import Mathlib
import Definitions.hex_bb.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPoint
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
import Theorems.hex_a2.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_isValueAt_coord_ratio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Ω : Type) [Field Ω] (y' : (Σ k, ι' k) → Ω) (z : (Σ k, ι' k) → ℂ) (k : K') (c : ι' k), z ∈ mcPts (mCoordIdeal y') → z ⟨k, c⟩ ≠ 0 → y' ⟨k, c⟩ ≠ 0 ∧ ∀ i : ι' k, IsValueAt y' (y' ⟨k, i⟩ / y' ⟨k, c⟩) z ((z ⟨k, c⟩)⁻¹ * z ⟨k, i⟩) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.CovGraph.isValueAt_coord_ratio | exact GlobalTheory.CompanionTheory.Ar.PB.CovGraph.isValueAt_coord_ratio | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.CovGraph.isValueAt_coord_ratio <;> assumption)
end _root_.GlobalTheory.T
