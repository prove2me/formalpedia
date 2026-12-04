-- Prove2me | Definitions.hex_46.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FinalW
-- name    : Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FinalW
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T13:37:40.303251+00:00
-- url     : https://prove2.me/theorems/46396ced-4a39-5094-a85e-ec160e02338c
-- title:
--   Final W
-- statement:
--   Definitions and structural lemmas for Final W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/FinalW.lean

import Definitions.hex_28.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_LocalAdelicEquivHolds
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
import Definitions.hex_81.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_DetAddDiagonalCons
import Definitions.hex_e5.hex_4b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_ApproximationAdelicHolds
import Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
import Definitions.hex_e5.hex_e6.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_WeakApproxAllOf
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end Formalism.L2.GenusGluing.Gen


