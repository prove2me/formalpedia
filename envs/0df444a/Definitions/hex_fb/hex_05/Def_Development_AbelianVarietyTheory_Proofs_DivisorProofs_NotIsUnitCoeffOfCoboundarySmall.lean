-- Prove2me | Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitCoeffOfCoboundarySmall
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitCoeffOfCoboundarySmall
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:12:41.842202+00:00
-- url     : https://prove2.me/theorems/fb057bc7-55ba-50d3-9501-eecd0e960c2d
-- title:
--   Not Is Unit Coeff Of Coboundary Small
-- statement:
--   Definitions and structural lemmas for Not Is Unit Coeff Of Coboundary Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Katz.SmallDeriv
variable {O : Type} [CommRing O] {d : ℕ}
def yZero : Fin d ⊕ Fin d → MvPowerSeries (Fin d) O := Sum.elim (fun i => X i) (fun _ => 0)
end GlobalTheory.Katz.SmallDeriv
namespace GlobalTheory.Katz.SmallDeriv
variable {O : Type} [CommRing O] {d : ℕ}
end GlobalTheory.Katz.SmallDeriv
namespace GlobalTheory.Katz.SmallDeriv
end GlobalTheory.Katz.SmallDeriv


