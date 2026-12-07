-- Prove2me | Definitions.hex_63.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalSectionBoundedNonzeroMultiple
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalSectionBoundedNonzeroMultiple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:14.953561+00:00
-- url     : https://prove2.me/theorems/63a5194c-2262-5f70-a49d-029de75b5d8c
-- title:
--   Cuspidal Section Bounded Nonzero Multiple
-- statement:
--   Definitions and structural lemmas for Cuspidal Section Bounded Nonzero Multiple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspidalSectionBoundedNonzeroMultiple.lean

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFiniteIntegralChartCoverFlagSpace
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_3f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FramedPointEvalNaturalWeightScaling
import Definitions.hex_23.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralChartCoverCuspFormNoPoleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GoodPts
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CuspBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.CuspBound
namespace GlobalTheory.CuspBound
end GlobalTheory.CuspBound


