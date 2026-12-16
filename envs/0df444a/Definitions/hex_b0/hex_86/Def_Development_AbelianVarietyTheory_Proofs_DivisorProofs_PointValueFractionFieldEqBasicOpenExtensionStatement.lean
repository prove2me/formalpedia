-- Prove2me | Definitions.hex_b0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueFractionFieldEqBasicOpenExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueFractionFieldEqBasicOpenExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:29:43.476645+00:00
-- url     : https://prove2.me/theorems/b0867f99-d336-5d7f-86d5-5a07da9508c8
-- title:
--   Point Value Fraction Field Eq Basic Open Extension Statement
-- statement:
--   Definitions and structural lemmas for Point Value Fraction Field Eq Basic Open Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointValueFractionFieldEqBasicOpenExtensionStatement.lean

import Mathlib
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueFractionFieldEqBasicOpenExtension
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


