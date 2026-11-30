-- Prove2me | Definitions.hex_8a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselInnerIntegralEqForm
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselInnerIntegralEqForm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:17.80175+00:00
-- url     : https://prove2.me/theorems/8a608515-c7ba-51c7-8455-3d55a4d0f9ad
-- title:
--   Bessel Inner Integral Eq Form
-- statement:
--   Definitions and structural lemmas for Bessel Inner Integral Eq Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselInnerIntegralEqForm.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.SgInf.InnerInt
end GlobalTheory.SgInf.InnerInt


