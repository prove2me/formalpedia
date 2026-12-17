-- Prove2me | Definitions.hex_46.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricPointClassFormMassEqCovolume
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricPointClassFormMassEqCovolume
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:07:38.285347+00:00
-- url     : https://prove2.me/theorems/4692462a-a4ee-5868-b1bf-a588db291360
-- title:
--   Hodge Metric Point Class Form Mass Eq Covolume
-- statement:
--   Definitions and structural lemmas for Hodge Metric Point Class Form Mass Eq Covolume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricPointClassFormMassEqCovolume.lean

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCurry
import Definitions.hex_33.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulConjTransposeEq
import Definitions.hex_ac.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComponentUniformisationBoundedDomainCompleStatement
import Definitions.hex_36.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationImageBoundedDomainEqOpenPartStatement
import Definitions.hex_dc.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComponentUniformisationFibreArithmeticGroupRelatStatement
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComponentUniformisationArithmeticGroupInvariantStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernTopPartHodgeMetricUniformisationImageStatement
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationNullSetsToPointClassNullStatement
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
namespace GlobalTheory.BaseVolume
end GlobalTheory.BaseVolume


