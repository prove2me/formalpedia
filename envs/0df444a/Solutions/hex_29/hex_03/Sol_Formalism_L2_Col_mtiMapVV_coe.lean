-- Prove2me | solution 1 for Formalism.L2.Col.mtiMapVV_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:20:32.918958+00:00
-- url     : https://prove2.me/submissions/cd1df5b4-7952-45b5-803b-1af40d5772fa

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (F : VV K lam) : ((mtiMapVV s lam F : VV K' lam) : Pol K' ι n) = map s F.1 := rfl
end Formalism.L2.Col
