-- Prove2me | Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteExtensionClassicalPointFactorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteExtensionClassicalPointFactorsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:22:22.182865+00:00
-- url     : https://prove2.me/theorems/1de9fb0d-ca2a-560f-88f6-5e11cd8a3962
-- title:
--   Exists Trait Finite Extension Classical Point Factors Statement
-- statement:
--   Definitions and structural lemmas for Exists Trait Finite Extension Classical Point Factors Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraitFiniteExtensionClassicalPointFactorsStatement.lean

import Mathlib
import Definitions.hex_8c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteExtensionClassicalPointFactors
import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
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


