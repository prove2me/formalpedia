-- Prove2me | Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataFactorPairingPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataFactorPairingPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:00:27.490307+00:00
-- url     : https://prove2.me/theorems/ac1b12e6-331d-56a5-973a-6f28618f4022
-- title:
--   Tensor Data Factor Pairing Pullback Statement
-- statement:
--   Definitions and structural lemmas for Tensor Data Factor Pairing Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataFactorPairingPullbackStatement.lean

import Mathlib
import Definitions.hex_53.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataFactorPairingPullback
import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


