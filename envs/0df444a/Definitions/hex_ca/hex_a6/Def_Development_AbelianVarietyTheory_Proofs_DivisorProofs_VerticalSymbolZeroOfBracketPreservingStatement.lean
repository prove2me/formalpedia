-- Prove2me | Definitions.hex_ca.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalSymbolZeroOfBracketPreservingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalSymbolZeroOfBracketPreservingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:28:27.575813+00:00
-- url     : https://prove2.me/theorems/caa674ac-3254-5acb-9535-fc0486f2817b
-- title:
--   Vertical Symbol Zero Of Bracket Preserving Statement
-- statement:
--   Definitions and structural lemmas for Vertical Symbol Zero Of Bracket Preserving Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalSymbolZeroOfBracketPreservingStatement.lean

import Mathlib
import Definitions.hex_bd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalSymbolZeroOfBracketPreserving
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


