-- Prove2me | Definitions.hex_b3.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperIdentificationChainAgreesGenericallyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperIdentificationChainAgreesGenericallyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:26.633742+00:00
-- url     : https://prove2.me/theorems/b3596bd3-2c35-5c5c-aae2-b9fab8d5df82
-- title:
--   Deeper Identification Chain Agrees Generically Statement
-- statement:
--   Definitions and structural lemmas for Deeper Identification Chain Agrees Generically Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeeperIdentificationChainAgreesGenericallyStatement.lean

import Mathlib
import Definitions.hex_ca.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperIdentificationChainAgreesGenerically
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


