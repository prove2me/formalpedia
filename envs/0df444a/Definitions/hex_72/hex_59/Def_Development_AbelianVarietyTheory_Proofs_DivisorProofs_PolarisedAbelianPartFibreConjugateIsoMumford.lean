-- Prove2me | Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPartFibreConjugateIsoMumford
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPartFibreConjugateIsoMumford
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T03:00:57.410899+00:00
-- url     : https://prove2.me/theorems/7259ef1a-5910-57f9-8892-b488a30d178c
-- title:
--   Polarised Abelian Part Fibre Conjugate Iso Mumford
-- statement:
--   Definitions and structural lemmas for Polarised Abelian Part Fibre Conjugate Iso Mumford, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedAbelianPartFibreConjugateIsoMumford.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_4e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerFibreConjugateEvaluationIsoStatement
import Definitions.hex_cc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFibreIsoSharpTorsionGivesFactorIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section


