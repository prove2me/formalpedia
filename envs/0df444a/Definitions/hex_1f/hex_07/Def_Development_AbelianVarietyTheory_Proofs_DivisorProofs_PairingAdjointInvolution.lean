-- Prove2me | Definitions.hex_1f.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingAdjointInvolution
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingAdjointInvolution
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:45:31.919027+00:00
-- url     : https://prove2.me/theorems/1f075f1b-6a47-5c36-b29e-9de587d6d153
-- title:
--   Pairing Adjoint Involution
-- statement:
--   Definitions and structural lemmas for Pairing Adjoint Involution, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairingAdjointInvolution.lean

import Mathlib
import Definitions.hex_d7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitSectionDivisorEq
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


