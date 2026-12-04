-- Prove2me | solution 1 for PositivityTheory.HtPt.Twhopf.btOrder_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:46:22.648906+00:00
-- url     : https://prove2.me/submissions/ab5fdf05-fcf2-4535-813a-45d23b1eaa74

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_04.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFinitePartMulConstant
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_7e.hex_b4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfDiv
import Definitions.hex_0d.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfFin
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
import Definitions.hex_41.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfMain
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_7d.Thm_PositivityTheory_HtPt_Twhopf_mem_order
import Theorems.hex_48.hex_6c.Thm_PositivityTheory_HtPt_Twhopf_regularAt_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twhopf
namespace PositivityTheory.HtPt.Twhopf
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    (hR : ∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = IsLocalRing.maximalIdeal R) {T : Type} [CommGroup T] [Finite T]
    (Γ : QFGroup R T) (U : Γ.G.left.Opens) (hU : ∀ g : Γ.G.left, Γ.G.hom g = IsLocalRing.closedPoint R → g ∈ U) :
    Γ.btOrder U = Γ.btOrder ⊤ := by
  ext f
  rw [mem_order, mem_order]
  refine ⟨fun hf t g _ => ?_, fun hf t g _ => hf t g trivial⟩
  rcases hR _ (Γ.G.hom g).isPrime with h | h
  · exact regularAt_generic R T Γ _ g h
  · exact hf t g (hU g (PrimeSpectrum.ext h))
end PositivityTheory.HtPt.Twhopf
