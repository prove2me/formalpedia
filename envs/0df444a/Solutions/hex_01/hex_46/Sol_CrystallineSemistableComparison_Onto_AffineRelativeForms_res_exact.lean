-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.AffineRelativeForms.res_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:14.696606+00:00
-- url     : https://prove2.me/submissions/57eb4b84-4de1-4b1b-bf7e-d3ac62b33bd2

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe w w' w''
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.AffineRelativeForms
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R)
  (U Q : ObjectProperty C)
namespace CrystallineSemistableComparison.Onto.AffineRelativeForms
theorem _root_.solution (hQ : Cosieve Q) (hle : U ⊓ Q ≤ U) (ι : Cx.Hom (RC F U hQ) (CH.cx (U.ι ⋙ F)) (RingHom.id R))
    (hι : ∀ n x, ι.f n x = x.1) (n : ℕ) : Function.Exact (ι.f n) ((resU F hle).pullC n) := by
  intro y
  constructor
  · intro hy
    refine ⟨⟨y, fun s hs => ?_⟩, hι n _⟩
    exact congrFun hy (liftQ U Q hQ s hs)
  · rintro ⟨x, rfl⟩
    rw [hι]
    funext s
    exact x.2 (s ⋙ ObjectProperty.ιOfLE hle) (s.obj 0).property.2
end CrystallineSemistableComparison.Onto.AffineRelativeForms
