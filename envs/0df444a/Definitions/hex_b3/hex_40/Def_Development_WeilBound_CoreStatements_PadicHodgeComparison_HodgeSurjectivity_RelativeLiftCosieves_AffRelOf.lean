-- Prove2me | Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:52:32.571956+00:00
-- url     : https://prove2.me/theorems/b3400f13-71c6-50d5-9a9e-3e6d7f6e1b11
-- title:
--   Aff Rel Of
-- statement:
--   Definitions and structural lemmas for Aff Rel Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/AffRelOf.lean

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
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
namespace CrystallineSemistableComparison.Onto
open Pb HT
namespace AffineRelativeForms
section Abstract
variable {R : Type} [CommRing R]
end Abstract
section Ses
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R)
  (U Q : ObjectProperty C)
def liftQ (hQ : Cosieve Q) {n : ℕ} (s : ComposableArrows U.FullSubcategory n) (hs : Q (s.obj 0).obj) :
    ComposableArrows (U ⊓ Q).FullSubcategory n :=
  ObjectProperty.lift (U ⊓ Q) (s ⋙ U.ι) fun j =>
    show U (s.obj j).obj ∧ Q (s.obj j).obj from ⟨(s.obj j).property, hQ (s.map (homOfLE (Fin.zero_le j))).hom hs⟩
end Ses
end AffineRelativeForms
end CrystallineSemistableComparison.Onto
end


