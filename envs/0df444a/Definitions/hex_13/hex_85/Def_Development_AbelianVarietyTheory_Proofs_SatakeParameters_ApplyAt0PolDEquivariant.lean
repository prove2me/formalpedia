-- Prove2me | Definitions.hex_13.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyAt0PolDEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyAt0PolDEquivariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:25:06.131275+00:00
-- url     : https://prove2.me/theorems/1385b3e0-a0c6-5152-9a32-b403d4d142bf
-- title:
--   Apply At0 Pol DEquivariant
-- statement:
--   Definitions and structural lemmas for Apply At0 Pol DEquivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ApplyAt0PolDEquivariant.lean

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.BasicNotions NumberField GlobalTheory.ThStr GlobalTheory.ThBe0 Classical
namespace GlobalTheory.ClassSumEquiv
open MvPolynomial
end GlobalTheory.ClassSumEquiv


