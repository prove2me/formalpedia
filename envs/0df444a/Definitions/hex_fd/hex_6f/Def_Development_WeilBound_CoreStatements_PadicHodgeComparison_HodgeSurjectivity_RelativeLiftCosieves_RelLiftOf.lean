-- Prove2me | Definitions.hex_fd.hex_6f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_RelLiftOf
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_RelLiftOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:46:18.89758+00:00
-- url     : https://prove2.me/theorems/fd6f4373-b050-59c6-aeb7-b940284bbf5c
-- title:
--   Rel Lift Of
-- statement:
--   Definitions and structural lemmas for Rel Lift Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/RelLiftOf.lean

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory.CatH (face toLast)
universe w v u
namespace CrystallineSemistableComparison.Onto
open Pb HT
namespace RelativeFormLift
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
def liftS {Q : ObjectProperty C} (hQ : Cosieve Q) {n : ℕ} (s : ComposableArrows C n) (hs : Q (s.obj 0)) :
    ComposableArrows Q.FullSubcategory n :=
  Q.lift s fun k => hQ (s.map (homOfLE (Fin.zero_le _))) hs
open Classical in

def extZ {Q : ObjectProperty C} (hQ : Cosieve Q) {n : ℕ} (b : CH.Cn (Q.ι ⋙ F) n) : CH.Cn F n :=
  fun s => if hs : Q (s.obj 0) then b (liftS hQ s hs) else 0
end RelativeFormLift
end CrystallineSemistableComparison.Onto
end


