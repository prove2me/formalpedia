-- Prove2me | Definitions.hex_4f.hex_47.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EigenFrameDualOf
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EigenFrameDualOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:11:43.448533+00:00
-- url     : https://prove2.me/theorems/4f47ee61-fee7-5e1c-9712-c2011888a95b
-- title:
--   Eigen Frame Dual Of
-- statement:
--   Definitions and structural lemmas for Eigen Frame Dual Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EigenFrameDualOf.lean

import Definitions.hex_75.hex_d5.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementEig
import Definitions.hex_89.hex_60.Def_ReciprocityTheory_EigenFrames_EigenSt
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
open NumberField
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.GD (InMul frameM)
open Formalism.L2.Col (Fields Sp)
open Formalism.L2.Ker (Amb DVar)
namespace CapelliMinorMembership
end CapelliMinorMembership
end Formalism.L2.AlgTh


