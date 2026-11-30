-- Prove2me | solution 1 for PositivityTheory.Xgp.c_bm_exists_hom.isValueAt_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:35:44.462759+00:00
-- url     : https://prove2.me/submissions/42029a31-be17-44b3-bb56-1f5d7b9f6af8

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_39.hex_58.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsValueAtZpow
import Theorems.hex_33.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_inv_367f1c26964d
import Theorems.hex_02.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_pow_d9d354672a82
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_hom
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ}
namespace PositivityTheory.Xgp.c_bm_exists_hom
theorem _root_.solution (hw : w ∈ mcPts (mCoordIdeal x)) {s : Ω} {v : ℂ} (h : IsValueAt x s w v) (hv : v ≠ 0)
    (n : ℤ) : IsValueAt x (s ^ n) w (v ^ n) := by
  have hs : s ≠ 0 := fun h0 => hv (isValueAt_zero hw (h0 ▸ h))
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using isValueAt_pow h m
  · simpa using isValueAt_pow (isValueAt_inv h hs hv) m
end PositivityTheory.Xgp.c_bm_exists_hom
