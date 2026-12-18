-- Prove2me | Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefDominantWeightPositivityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefDominantWeightPositivityStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T02:19:33.485091+00:00
-- url     : https://prove2.me/theorems/20c9d9fe-e2c5-50af-aec2-31390c16517c
-- title:
--   Nef Dominant Weight Positivity Statement
-- statement:
--   Definitions and structural lemmas for Nef Dominant Weight Positivity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefDominantWeightPositivityStatement.lean

import Mathlib
import Definitions.hex_83.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefDominantWeightPositivity
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfCurveDegreesNonneg
import Definitions.hex_1f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullback
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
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


