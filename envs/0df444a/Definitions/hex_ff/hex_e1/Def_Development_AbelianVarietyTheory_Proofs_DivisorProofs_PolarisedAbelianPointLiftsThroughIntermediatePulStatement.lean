-- Prove2me | Definitions.hex_ff.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPointLiftsThroughIntermediatePulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPointLiftsThroughIntermediatePulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:00:27.72725+00:00
-- url     : https://prove2.me/theorems/ffe1cc39-c7c1-5d2a-8ddb-fed1a4cbcef0
-- title:
--   Polarised Abelian Point Lifts Through Intermediate Pul Statement
-- statement:
--   Definitions and structural lemmas for Polarised Abelian Point Lifts Through Intermediate Pul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedAbelianPointLiftsThroughIntermediatePulStatement.lean

import Mathlib
import Definitions.hex_de.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPointLiftsThroughIntermediatePul
import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastMore
import Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormPsiPullLocalRingsOfIntegersStatement
import Definitions.hex_fe.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiNormIff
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
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory


