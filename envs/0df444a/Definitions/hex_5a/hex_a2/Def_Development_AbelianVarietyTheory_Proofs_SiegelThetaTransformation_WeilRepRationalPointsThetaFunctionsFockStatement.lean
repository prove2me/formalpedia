-- Prove2me | Definitions.hex_5a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilRepRationalPointsThetaFunctionsFockStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilRepRationalPointsThetaFunctionsFockStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:03:51.97444+00:00
-- url     : https://prove2.me/theorems/5aa26e48-395e-51c3-8546-a7e41d7e0d6d
-- title:
--   Weil Rep Rational Points Theta Functions Fock Statement
-- statement:
--   Definitions and structural lemmas for Weil Rep Rational Points Theta Functions Fock Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilRepRationalPointsThetaFunctionsFockStatement.lean

import Mathlib
import Definitions.hex_56.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilRepRationalPointsThetaFunctionsFock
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


