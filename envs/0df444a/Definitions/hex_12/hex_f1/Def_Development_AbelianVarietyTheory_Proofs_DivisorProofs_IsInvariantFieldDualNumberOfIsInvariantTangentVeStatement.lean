-- Prove2me | Definitions.hex_12.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvariantFieldDualNumberOfIsInvariantTangentVeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvariantFieldDualNumberOfIsInvariantTangentVeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:23:57.99634+00:00
-- url     : https://prove2.me/theorems/12f13b77-20a0-5997-b25d-462eb08a5938
-- title:
--   Is Invariant Field Dual Number Of Is Invariant Tangent Ve Statement
-- statement:
--   Definitions and structural lemmas for Is Invariant Field Dual Number Of Is Invariant Tangent Ve Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInvariantFieldDualNumberOfIsInvariantTangentVeStatement.lean

import Mathlib
import Definitions.hex_e1.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvariantFieldDualNumberOfIsInvariantTangentVe
import Mathlib
import Definitions.hex_93.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogDerivativesCoboundaryCoeffsMemMaximalIdeal
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory


