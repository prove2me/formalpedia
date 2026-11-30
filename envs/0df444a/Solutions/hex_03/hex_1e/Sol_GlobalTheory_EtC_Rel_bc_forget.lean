-- Prove2me | solution 1 for GlobalTheory.EtC.Rel.bc_forget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:55:05.106135+00:00
-- url     : https://prove2.me/submissions/f0a07aff-60cc-447e-bedc-1cc38f032a03

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Rel
variable (X : Scheme.{0})
variable {X} {Y : Scheme.{0}} (f : Y ⟶ X)
set_option backward.isDefEq.respectTransparency.types false
namespace GlobalTheory.EtC.Rel
theorem _root_.solution : bc f ⋙ Scheme.Etale.forget Y = Scheme.Etale.forget X ⋙ Over.pullback f := rfl
end GlobalTheory.EtC.Rel
