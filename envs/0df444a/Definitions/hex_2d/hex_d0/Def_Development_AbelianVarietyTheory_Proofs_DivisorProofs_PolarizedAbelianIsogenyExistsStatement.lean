-- Prove2me | Definitions.hex_2d.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianIsogenyExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianIsogenyExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:14.474028+00:00
-- url     : https://prove2.me/theorems/2dd0b0f2-78e5-58f9-bbdc-6939a8dab544
-- title:
--   Polarized Abelian Isogeny Exists Statement
-- statement:
--   Definitions and structural lemmas for Polarized Abelian Isogeny Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizedAbelianIsogenyExistsStatement.lean

import Mathlib
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianIsogenyExists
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


