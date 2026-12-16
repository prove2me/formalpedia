-- Prove2me | Definitions.hex_1e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComponentUniformisationArithmeticGroupInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComponentUniformisationArithmeticGroupInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:32:54.536882+00:00
-- url     : https://prove2.me/theorems/1ee7b8b8-28bc-57b7-9490-66df5cb52d83
-- title:
--   Component Uniformisation Arithmetic Group Invariant
-- statement:
--   Definitions and structural lemmas for Component Uniformisation Arithmetic Group Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ComponentUniformisationArithmeticGroupInvariant.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMoebZero
import Definitions.hex_45.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompMapAndFrDense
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
namespace GlobalTheory.UnfInv
end GlobalTheory.UnfInv


