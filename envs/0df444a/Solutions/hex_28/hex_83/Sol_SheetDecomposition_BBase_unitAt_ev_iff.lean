-- Prove2me | solution 1 for SheetDecomposition.BBase.unitAt_ev_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:30:16.88043+00:00
-- url     : https://prove2.me/submissions/180ed461-b392-462e-9b56-e40b00472ae3

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_61.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_PrimeIdealOfFromSpec
import Theorems.hex_fe.hex_34.Thm_SheetDecomposition_BBase_genMap_germ
import Theorems.hex_c1.hex_20.Thm_SheetDecomposition_BBase_unitAt_iff
import Theorems.hex_91.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_RegAtRing_genMap_germ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.BBase
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace SheetDecomposition.BBase
theorem _root_.solution (hξ : IsCptGen ξ) {U : X.Opens} (hU : IsAffineOpen U) (q : Cpt ξ) (hq : q.1 ∈ U)
    (hg : genPt ξ ∈ U) (s : Γ(X, U)) :
    unitAt ξ q (ev ξ U hg s) ↔ s ∉ (hU.primeIdealOf ⟨q.1, hq⟩).asIdeal := by
  rw [← genMap_germ q U hq hg, unitAt_iff hξ]
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (U := U) ⟨q.1, hq⟩
  have := hU.isLocalization_stalk ⟨q.1, hq⟩
  exact IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk q.1) (hU.primeIdealOf ⟨q.1, hq⟩).asIdeal s
end SheetDecomposition.BBase
