-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.unimodGenus_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:51.695942+00:00
-- url     : https://prove2.me/submissions/8277cd2a-8050-4e3d-82f7-9c5d4fddc10d

import Definitions.hex_28.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_LocalAdelicEquivHolds
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
import Definitions.hex_81.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_DetAddDiagonalCons
import Definitions.hex_e5.hex_4b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_ApproximationAdelicHolds
import Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
import Definitions.hex_e5.hex_e6.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_WeakApproxAllOf
import Definitions.hex_46.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FinalW
import Theorems.hex_ff.hex_f1.Thm_Formalism_L2_GenusGluing_Gen_weakApproximation_unitary
import Theorems.hex_ef.hex_00.Thm_Formalism_L2_GenusGluing_Gen_localAdelicEquiv_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) : UnimodGenusLoc E n ↔ UnimodGenus hc n :=
  localAdelicEquiv_holds F E hc n (weakApproximation_unitary hc n)
end Formalism.L2.GenusGluing.Gen
