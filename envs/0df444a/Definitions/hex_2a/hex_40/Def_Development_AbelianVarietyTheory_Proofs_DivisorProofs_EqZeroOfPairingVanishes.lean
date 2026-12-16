-- Prove2me | Definitions.hex_2a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPairingVanishes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfPairingVanishes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:36.036881+00:00
-- url     : https://prove2.me/theorems/2a4096d8-13d9-5cb8-b5b1-8d6fbbd1f92a
-- title:
--   Eq Zero Of Pairing Vanishes
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Pairing Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfPairingVanishes.lean

import Mathlib
import Definitions.hex_37.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NondegenerateIntegralForm
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct


