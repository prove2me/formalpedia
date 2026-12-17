-- Prove2me | Definitions.hex_b5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjModelClosedFiberIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjModelClosedFiberIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:49:57.456617+00:00
-- url     : https://prove2.me/theorems/b507b20f-6211-52dd-81f9-8fc35f7c39e3
-- title:
--   Proj Model Closed Fiber Integral Statement
-- statement:
--   Definitions and structural lemmas for Proj Model Closed Fiber Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjModelClosedFiberIntegralStatement.lean

import Mathlib
import Definitions.hex_77.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjModelClosedFiberIntegral
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.TrueGeo
open scoped ENNReal Classical
open Limits


