-- Prove2me | Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDescendsSameValueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDescendsSameValueStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:49:34.002937+00:00
-- url     : https://prove2.me/theorems/96916b8b-bc78-55ab-8fd6-8448227792a3
-- title:
--   Metric Descends Same Value Statement
-- statement:
--   Definitions and structural lemmas for Metric Descends Same Value Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricDescendsSameValueStatement.lean

import Mathlib
import Definitions.hex_7d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDescendsSameValue
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedRankOne
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_83.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnRegularFlagged
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.MixDens GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open scoped Classical


