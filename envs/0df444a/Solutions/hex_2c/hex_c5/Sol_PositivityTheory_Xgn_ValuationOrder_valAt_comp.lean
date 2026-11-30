-- Prove2me | solution 1 for PositivityTheory.Xgn.ValuationOrder.valAt_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:24:11.500966+00:00
-- url     : https://prove2.me/submissions/3141b224-74d7-4cca-a494-52f3fcd871c6

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
import Theorems.hex_85.hex_c2.Thm_PositivityTheory_Xgn_ValuationOrder_stalk_comp
import Theorems.hex_f7.hex_0b.Thm_PositivityTheory_Xgn_ValuationOrder_genMap_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ValuationOrder
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace PositivityTheory.Xgn.ValuationOrder
theorem _root_.solution {V C : Type} [CommRing V] [IsLocalRing V] [CommRing C] [IsLocalRing C]
    (φ : V →+* C) {z : Spec (CommRingCat.of V) ⟶ X}
    (h : genPt ξ ⤳ centre (Spec.map (CommRingCat.ofHom φ) ≫ z)) {a : Ω} {r : V} (hv : ValAt ξ z a r) :
    ValAt ξ (Spec.map (CommRingCat.ofHom φ) ≫ z) a (φ r) := by
  obtain ⟨_, s, rfl, rfl⟩ := hv
  refine ⟨h, (X.presheaf.stalkSpecializes (specializes_comp z (CommRingCat.ofHom φ))).hom s,
    genMap_spec h _ s, ?_⟩
  exact congrArg (fun f => f.hom s) (stalk_comp z (CommRingCat.ofHom φ))
end PositivityTheory.Xgn.ValuationOrder
