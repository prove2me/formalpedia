-- Prove2me | Definitions.hex_aa.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondOrderSymbolBracketRescaleByUnitPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondOrderSymbolBracketRescaleByUnitPowStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:42:51.665486+00:00
-- url     : https://prove2.me/theorems/aaf58528-0ea1-5623-b3c5-6ba9e3529d04
-- title:
--   Second Order Symbol Bracket Rescale By Unit Pow Statement
-- statement:
--   Definitions and structural lemmas for Second Order Symbol Bracket Rescale By Unit Pow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondOrderSymbolBracketRescaleByUnitPowStatement.lean

import Mathlib
import Definitions.hex_a6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondOrderSymbolBracketRescaleByUnitPow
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


