-- Prove2me | solution 1 for Formalism.L2.Col.wmp_hStd_osmul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:31:19.558178+00:00
-- url     : https://prove2.me/submissions/e54d6094-9f53-43ad-867b-caad3780a8ab

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (u z : Sp E n) (s : 𝓞 E) :
    hStd E n u (s • z) = algebraMap (𝓞 E) E s * hStd E n u z := by
  rw [← algebraMap_smul E s z, map_smul, smul_eq_mul]
end Formalism.L2.Col
