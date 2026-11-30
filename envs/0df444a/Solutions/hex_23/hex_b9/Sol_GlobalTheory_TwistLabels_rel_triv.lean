-- Prove2me | solution 1 for GlobalTheory.TwistLabels.rel_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:36:46.51689+00:00
-- url     : https://prove2.me/submissions/8c36d840-c263-4186-97b6-467edc9dffb6

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_95.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemTwistByCompatibleRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.TwistLabels
variable {O : Type} [CommRing O] {N : NumD O} {k : ℕ} {β : N.Form k} {u r : Oˣ} {j : ℕ}
namespace GlobalTheory.TwistLabels
theorem _root_.solution (h : r ^ j = u) (z : N.X) : TwRel β u r (N.qTriv j z) ((N.twist β u).qTriv j z) := by
  refine ⟨rfl, rfl, fun χ => ?_⟩
  change (N.twist β u).τ z χ = N.τ z χ * r ^ β.be (j • z) χ
  rw [N.twist_τ, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast, h]
end GlobalTheory.TwistLabels
