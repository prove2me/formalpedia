-- Prove2me | Definitions.hex_16.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumTransportsHeisenbergMatrixCoeffs
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumTransportsHeisenbergMatrixCoeffs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:39:21.806207+00:00
-- url     : https://prove2.me/theorems/164fc679-6c8f-5623-9fd6-b6c776da16a1
-- title:
--   Weil Datum Transports Heisenberg Matrix Coeffs
-- statement:
--   Definitions and structural lemmas for Weil Datum Transports Heisenberg Matrix Coeffs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilDatumTransportsHeisenbergMatrixCoeffs.lean

import Mathlib
import Definitions.hex_b8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionScalarProductPreservedIsometry
import Definitions.hex_ee.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisThetaLaws
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PhaseApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.WeilCoeff
end GlobalTheory.WeilCoeff


