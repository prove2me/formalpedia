-- Prove2me | Definitions.hex_ac.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueFractionFieldCommVectorFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueFractionFieldCommVectorFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:19:43.66134+00:00
-- url     : https://prove2.me/theorems/acf98376-3d83-587f-a81a-633334ccbfcd
-- title:
--   Point Value Fraction Field Comm Vector Field Statement
-- statement:
--   Definitions and structural lemmas for Point Value Fraction Field Comm Vector Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointValueFractionFieldCommVectorFieldStatement.lean

import Mathlib
import Definitions.hex_53.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueFractionFieldCommVectorField
import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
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
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory


