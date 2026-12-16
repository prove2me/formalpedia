-- Prove2me | Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFlagEqOfPluckerPointsEqFieldPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFlagEqOfPluckerPointsEqFieldPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:38:18.980101+00:00
-- url     : https://prove2.me/theorems/fa0d200e-e0a4-5625-a0d0-cab9b6acaff1
-- title:
--   Lie Flag Eq Of Plucker Points Eq Field Points Statement
-- statement:
--   Definitions and structural lemmas for Lie Flag Eq Of Plucker Points Eq Field Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieFlagEqOfPluckerPointsEqFieldPointsStatement.lean

import Mathlib
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFlagEqOfPluckerPointsEqFieldPoints
import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLBOfFiniteFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagPlucker


