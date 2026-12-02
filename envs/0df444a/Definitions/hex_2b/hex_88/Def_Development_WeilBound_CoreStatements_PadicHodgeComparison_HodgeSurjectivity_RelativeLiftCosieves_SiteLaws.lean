-- Prove2me | Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:44:00.118156+00:00
-- url     : https://prove2.me/theorems/2b88c973-252c-5c90-b362-5d0a7928d321
-- title:
--   Site Laws
-- statement:
--   Definitions and structural lemmas for Site Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/SiteLaws.lean

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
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
namespace CrystallineSemistableComparison.Onto
open Pb HT
namespace CosieveSiteLaws
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}
abbrev ptZ (q : Z ⟶ Spec (CommRingCat.of K)) (T : Thick (smFun Z q)) : Spec (CommRingCat.of (T.B ⧸ T.J)) ⟶ Z :=
  pt (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T
end CosieveSiteLaws
end CrystallineSemistableComparison.Onto


