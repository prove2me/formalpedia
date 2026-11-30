-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.weylDualityLattice_of_nabla_fg_bidual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:05:47.918169+00:00
-- url     : https://prove2.me/submissions/2023d0c1-3257-4ac7-8cde-22a33c40d121

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
import Theorems.hex_15.hex_e4.Thm_Formalism_MainNotions_G_ColumnFamilies_rationalMonoid_le_integralMonoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hNab : NablaContragredientEqDualLatticeDelta) (hFG : DeltaFinitelyGenerated) (hBid : LatticeBiduality) : WeylDualityLattice D := by
  unfold Formalism.MainNotions.CovariantDegrees.WeylDualityLattice
  intro p _ O _ _ _ _ S n V _ _ _ _ E mu v v' hI hH himg
  have hspan : Submodule.span (KK O) (Delta (O := O) E v : Set V) = ⊤ := by
    rw [eq_top_iff, ← hI.2.2.2]
    refine Submodule.span_le.2 ?_
    rintro x ⟨u, hu, rfl⟩
    apply Submodule.subset_span
    show u v ∈ Delta (O := O) E v
    exact Submodule.subset_span ⟨u, rationalMonoid_le_integralMonoid E hu, rfl⟩
  have hB := hBid O V (Delta (O := O) E v) (hFG p O S n V E mu v v' hI hH himg) hspan
  rw [hNab p O S n V E mu v v' hI hH himg]
  exact hB
end Formalism.MainNotions.G.ColumnFamilies
