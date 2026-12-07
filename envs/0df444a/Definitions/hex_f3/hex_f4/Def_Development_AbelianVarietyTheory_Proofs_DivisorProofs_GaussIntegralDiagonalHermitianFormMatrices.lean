-- Prove2me | Definitions.hex_f3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralDiagonalHermitianFormMatrices
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralDiagonalHermitianFormMatrices
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:23.004716+00:00
-- url     : https://prove2.me/theorems/f3f47cf5-5390-506c-ab0b-4ada8f84140a
-- title:
--   Gauss Integral Diagonal Hermitian Form Matrices
-- statement:
--   Definitions and structural lemmas for Gauss Integral Diagonal Hermitian Form Matrices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussIntegralDiagonalHermitianFormMatrices.lean

import Mathlib
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_af.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralCompAddEquivRescaleStatement
import Definitions.hex_6f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGaussIntegralCompactOpenPiStatement
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenSubgroupExhaustionStatement
import Definitions.hex_f9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussIntegralNormFormScaledEqSignAbsInvStatement
import Definitions.hex_ed.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadExtTopologyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
namespace GlobalTheory.KSp
end GlobalTheory.KSp


