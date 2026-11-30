-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_pivotMinor_congr_a1a7b556f46a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:41:53.204363+00:00
-- url     : https://prove2.me/submissions/7f4941b9-87ba-4360-9118-07510e7552b5

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable {R : Type} [CommRing R]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution {n j : ℕ} (M M' : Matrix (Fin n) (Fin n) R)
    (hM : ∀ r c : Fin n, (r : ℕ) < j → (c : ℕ) < j → M r c = M' r c) (a : Fin (n - 1)) (b : Fin n)
    (ha : (a : ℕ) < j) (hb : (b : ℕ) < j) : pivotMinor M a b = pivotMinor M' a b := by
  unfold pivotMinor
  congr 1
  ext r c
  simp only [Matrix.submatrix_apply]
  apply hM
  · simp only [Fin.val_castLE]; have := r.2; omega
  · simp only [pivotCols]; split_ifs with hc
    · simp only; omega
    · exact hb
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
