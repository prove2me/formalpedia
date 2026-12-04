-- Prove2me | Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:09:38.062315+00:00
-- url     : https://prove2.me/theorems/e104bb15-7874-5c4b-bb0c-3338eb1ed08f
-- title:
--   Constant Coeff Exp Sub
-- statement:
--   Definitions and structural lemmas for Constant Coeff Exp Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffExpSub.lean

import Mathlib
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_2e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBinomial
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BoundedOnFramesIffIntegralOnFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing
namespace GlobalTheory.WachExp
open PowerSeries
end GlobalTheory.WachExp
namespace GlobalTheory.WachExp
open PowerSeries
variable {l : ℕ} [Fact l.Prime] (LL : FinExt l)
end GlobalTheory.WachExp
namespace GlobalTheory.WachExp
open PowerSeries
end GlobalTheory.WachExp


