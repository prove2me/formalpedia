-- Prove2me | Definitions.hex_67.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLabelCommonGenericFibrePullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLabelCommonGenericFibrePullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:42:56.433111+00:00
-- url     : https://prove2.me/theorems/67ceb4fb-ea45-5124-9342-206b067315cd
-- title:
--   Exists Theta Label Common Generic Fibre Pullback Statement
-- statement:
--   Definitions and structural lemmas for Exists Theta Label Common Generic Fibre Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaLabelCommonGenericFibrePullbackStatement.lean

import Mathlib
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLabelCommonGenericFibrePullback
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory


