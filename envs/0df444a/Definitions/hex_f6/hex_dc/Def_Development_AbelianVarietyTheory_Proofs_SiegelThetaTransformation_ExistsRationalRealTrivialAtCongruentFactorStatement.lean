-- Prove2me | Definitions.hex_f6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalRealTrivialAtCongruentFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalRealTrivialAtCongruentFactorStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T21:20:54.298906+00:00
-- url     : https://prove2.me/theorems/f6dce776-232b-5477-9cb2-3d226891283d
-- title:
--   Exists Rational Real Trivial At Congruent Factor Statement
-- statement:
--   Definitions and structural lemmas for Exists Rational Real Trivial At Congruent Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsRationalRealTrivialAtCongruentFactorStatement.lean

import Mathlib
import Definitions.hex_b9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalRealTrivialAtCongruentFactor
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


