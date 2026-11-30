-- Prove2me | solution 1 for PositivityTheory.HtPt.Unc.finite_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:22:42.69286+00:00
-- url     : https://prove2.me/submissions/1f6d3dcd-d608-48b1-b3e3-c7178e98785a

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_4b.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValAtRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Unc
namespace PositivityTheory.HtPt.Unc
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) (U U' : X.Opens), IsFinite (U.ι ≫ f) → (∀ x : X, f x = IsLocalRing.closedPoint R → x ∈ U') → U ≤ U' := by
  intro R _ _ X f U U' hU hU' x hx
  let x' : U.toScheme := ⟨x, hx⟩
  have hc : IsClosed ((U.ι ≫ f) '' closure {x'}) := (U.ι ≫ f).isClosedMap _ isClosed_closure
  have hs : (U.ι ≫ f) x' ⤳ IsLocalRing.closedPoint R := IsLocalRing.specializes_closedPoint (R := R) _
  obtain ⟨y, hy, e⟩ := hs.mem_closed hc ⟨x', subset_closure rfl, rfl⟩
  have h1 : U.ι x' ⤳ U.ι y := (specializes_iff_mem_closure.2 hy).map U.ι.continuous
  exact h1.mem_open U'.isOpen (hU' _ (by rw [← Scheme.Hom.comp_apply]; exact e))
end PositivityTheory.HtPt.Unc
