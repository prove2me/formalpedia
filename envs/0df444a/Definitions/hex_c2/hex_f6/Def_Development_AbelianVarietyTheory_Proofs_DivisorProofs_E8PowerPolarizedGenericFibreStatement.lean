-- Prove2me | Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerPolarizedGenericFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerPolarizedGenericFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:10.76548+00:00
-- url     : https://prove2.me/theorems/c2f66ea5-2252-5b60-b7bb-c88e88283e1d
-- title:
--   E8 Power Polarized Generic Fibre Statement
-- statement:
--   Definitions and structural lemmas for E8 Power Polarized Generic Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/E8PowerPolarizedGenericFibreStatement.lean

import Mathlib
import Definitions.hex_78.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8PowerPolarizedGenericFibre
import Mathlib
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8LB
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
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


