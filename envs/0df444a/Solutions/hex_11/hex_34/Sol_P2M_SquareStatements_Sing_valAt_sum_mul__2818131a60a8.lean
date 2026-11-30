-- Prove2me | solution 1 for P2M_SquareStatements_Sing_valAt_sum_mul__2818131a60a8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:08.070229+00:00
-- url     : https://prove2.me/submissions/675aa331-ed73-47e4-b3ba-8ee030fffdcc

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_a0.hex_64.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_BlockDiagMinorNeZero
import Theorems.hex_ed.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_regVal_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SquareStatements SquareStatements.Sing
open MvPolynomial Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
  GlobalTheory.CompanionTheory.Ar.PB.CPts GlobalTheory.CompanionTheory.Ar.PB.ValRing GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {w : (Σ k, ι k) → ℂ}
namespace SquareStatements.Sing
theorem _root_.solution (hw : w ∈ mcPts (mCoordIdeal x)) {σ : Type} (S : Finset σ) (a b : σ → Ω)
    (ha : ∀ m, a m ∈ regRing x w) (hb : ∀ m, b m ∈ regRing x w) :
    valAt x (∑ m ∈ S, a m * b m) w = ∑ m ∈ S, valAt x (a m) w * valAt x (b m) w := by
  have e : (∑ m ∈ S, a m * b m) =
      ((∑ m ∈ S, (⟨a m, ha m⟩ : regRing x w) * ⟨b m, hb m⟩ : regRing x w) : Ω) := by
    push_cast; rfl
  rw [e, ← regVal_apply hw, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, regVal_apply, regVal_apply]
end SquareStatements.Sing
