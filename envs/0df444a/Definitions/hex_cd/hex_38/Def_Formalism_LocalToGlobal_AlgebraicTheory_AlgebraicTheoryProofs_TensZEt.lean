-- Prove2me | Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:50:15.270595+00:00
-- url     : https://prove2.me/theorems/cd38d778-ed29-526e-82d2-57836f501216
-- title:
--   Tens ZEt
-- statement:
--   Definitions and structural lemmas for Tens ZEt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean

import Definitions.hex_6b.hex_61.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementC
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH thetaZ)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.CM (omegaK)
namespace TensorIntegralTorsion
end TensorIntegralTorsion
open TensorIntegralTorsion
end Formalism.L2.AlgTh


