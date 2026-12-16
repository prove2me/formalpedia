-- Prove2me | Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPowerMulGlobalFunctionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPowerMulGlobalFunctionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:33:22.839554+00:00
-- url     : https://prove2.me/theorems/91916964-e82d-5abb-8ab6-f3b7710ee700
-- title:
--   Exists Section Power Mul Global Function Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Power Mul Global Function Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionPowerMulGlobalFunctionStatement.lean

import Mathlib
import Definitions.hex_fc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPowerMulGlobalFunction
import Mathlib
import Definitions.hex_15.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOpSub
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


