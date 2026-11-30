-- Prove2me | Definitions.hex_c9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDerivativeEqZeroOfSymmetricFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDerivativeEqZeroOfSymmetricFrameStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:13:27.378972+00:00
-- url     : https://prove2.me/theorems/c947be88-4c2d-5f65-b77e-43c0c46144eb
-- title:
--   De Rham Derivative Eq Zero Of Symmetric Frame Statement
-- statement:
--   Definitions and structural lemmas for De Rham Derivative Eq Zero Of Symmetric Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamDerivativeEqZeroOfSymmetricFrameStatement.lean

import Mathlib
import Definitions.hex_d6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDerivativeEqZeroOfSymmetricFrame
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


