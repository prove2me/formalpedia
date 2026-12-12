-- Prove2me | Definitions.hex_d4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGeneratorLambdaPullbackComplexPointOfEqOnOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGeneratorLambdaPullbackComplexPointOfEqOnOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:14:06.672554+00:00
-- url     : https://prove2.me/theorems/d4768ae9-0047-56d5-a5d4-a08416a4db51
-- title:
--   Has Generator Lambda Pullback Complex Point Of Eq On Open Statement
-- statement:
--   Definitions and structural lemmas for Has Generator Lambda Pullback Complex Point Of Eq On Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasGeneratorLambdaPullbackComplexPointOfEqOnOpenStatement.lean

import Mathlib
import Definitions.hex_1e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGeneratorLambdaPullbackComplexPointOfEqOnOpen
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory


