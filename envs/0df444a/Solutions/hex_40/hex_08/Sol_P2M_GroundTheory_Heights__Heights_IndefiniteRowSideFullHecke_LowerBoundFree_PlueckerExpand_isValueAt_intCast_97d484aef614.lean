-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_isValueAt_intCast_97d484aef614
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:20:51.582791+00:00
-- url     : https://prove2.me/submissions/18ae9a54-a73c-4dbf-a949-f2fec851dc38

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_e4.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPlueckerExpand
import Theorems.hex_4c.hex_96.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_C_zero_b41b49555e2b
import Theorems.hex_8a.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_one_0a1e8350c35d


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.PlueckerExpand
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.PlueckerExpand
theorem _root_.solution (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) (n : ℤ) :
    IsValueAt y (n : Ω) z (n : ℂ) :=
  ⟨0, C n, 1, isMultiHomog_C_zero n, isMultiHomog_one, by simp, by simp, by simp, by simp⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.PlueckerExpand
