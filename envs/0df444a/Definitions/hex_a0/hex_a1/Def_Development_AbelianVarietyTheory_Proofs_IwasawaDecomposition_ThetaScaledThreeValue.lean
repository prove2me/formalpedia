-- Prove2me | Definitions.hex_a0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaScaledThreeValue
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaScaledThreeValue
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T21:12:19.08056+00:00
-- url     : https://prove2.me/theorems/a0a1499f-52ad-5e28-bedb-4500fc0ceb4d
-- title:
--   Theta Scaled Three Value
-- statement:
--   Definitions and structural lemmas for Theta Scaled Three Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaScaledThreeValue.lean

import Mathlib
import Definitions.hex_57.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRigFr
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBilRatio
import Definitions.hex_cb.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRatioSer
import Definitions.hex_e8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.RayHoriz GlobalTheory.RayRos GlobalTheory.RayRosEx
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RayRosEx.ThetaPull
section Jets
variable {S : Type} [CommRing S] {ρ : Type}
end Jets
section Vals
end Vals
end GlobalTheory.RayRosEx.ThetaPull


