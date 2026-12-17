-- Prove2me | Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationNullSetsToPointClassNullStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationNullSetsToPointClassNullStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:34.037886+00:00
-- url     : https://prove2.me/theorems/3fa4a892-e1b3-5fe8-af11-4ad9926dd9b1
-- title:
--   Uniformisation Null Sets To Point Class Null Statement
-- statement:
--   Definitions and structural lemmas for Uniformisation Null Sets To Point Class Null Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformisationNullSetsToPointClassNullStatement.lean

import Mathlib
import Definitions.hex_8f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationNullSetsToPointClassNull
import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open MeasureTheory Formalism.DegreeFormula GlobalTheory.TrueCx


