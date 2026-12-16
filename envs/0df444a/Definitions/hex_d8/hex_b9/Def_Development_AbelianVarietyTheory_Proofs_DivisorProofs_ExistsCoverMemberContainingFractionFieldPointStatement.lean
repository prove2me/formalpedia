-- Prove2me | Definitions.hex_d8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverMemberContainingFractionFieldPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverMemberContainingFractionFieldPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:26:22.207496+00:00
-- url     : https://prove2.me/theorems/d8b9e3ae-5731-5936-a21f-c3f5d8262da4
-- title:
--   Exists Cover Member Containing Fraction Field Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Cover Member Containing Fraction Field Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoverMemberContainingFractionFieldPointStatement.lean

import Mathlib
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverMemberContainingFractionFieldPoint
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


