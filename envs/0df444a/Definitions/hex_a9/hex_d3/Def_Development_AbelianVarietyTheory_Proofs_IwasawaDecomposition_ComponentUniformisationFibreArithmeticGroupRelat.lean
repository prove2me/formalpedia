-- Prove2me | Definitions.hex_a9.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComponentUniformisationFibreArithmeticGroupRelat
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComponentUniformisationFibreArithmeticGroupRelat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:05:24.924527+00:00
-- url     : https://prove2.me/theorems/a9d3db65-9867-5a11-8da3-981a29f29611
-- title:
--   Component Uniformisation Fibre Arithmetic Group Relat
-- statement:
--   Definitions and structural lemmas for Component Uniformisation Fibre Arithmetic Group Relat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ComponentUniformisationFibreArithmeticGroupRelat.lean

import Mathlib
import Definitions.hex_52.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtOfFrameEqOfPointEq
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMoebZero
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
namespace GlobalTheory.UnifFibre
end GlobalTheory.UnifFibre


