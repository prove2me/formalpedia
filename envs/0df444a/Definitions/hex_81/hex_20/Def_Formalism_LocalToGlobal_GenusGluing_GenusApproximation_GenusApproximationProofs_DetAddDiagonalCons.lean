-- Prove2me | Definitions.hex_81.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_DetAddDiagonalCons
-- name    : Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_DetAddDiagonalCons
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:29:43.360479+00:00
-- url     : https://prove2.me/theorems/8120eb3a-a2ed-55ff-81ec-991c1753d56b
-- title:
--   Det Add Diagonal Cons
-- statement:
--   Definitions and structural lemmas for Det Add Diagonal Cons, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/DetAddDiagonalCons.lean

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
end Formalism.L2.GenusGluing.Gen


