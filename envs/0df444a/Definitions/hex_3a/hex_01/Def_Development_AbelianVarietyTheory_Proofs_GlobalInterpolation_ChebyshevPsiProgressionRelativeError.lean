-- Prove2me | Definitions.hex_3a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChebyshevPsiProgressionRelativeError
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChebyshevPsiProgressionRelativeError
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T03:50:48.091635+00:00
-- url     : https://prove2.me/theorems/3a015fcb-9952-5eb7-b97d-8c63c5ff36ae
-- title:
--   Chebyshev Psi Progression Relative Error
-- statement:
--   Definitions and structural lemmas for Chebyshev Psi Progression Relative Error, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ChebyshevPsiProgressionRelativeError.lean

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLeStatement
import Definitions.hex_58.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RepulsionStatement
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalfStatement
import Definitions.hex_67.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExceptionalDirichletZeroUniqueZeroFreeRegionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
namespace GlobalTheory.Lin.PsiRel
end GlobalTheory.Lin.PsiRel


