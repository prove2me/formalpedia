-- Prove2me | solution 1 for UpperTheory.V.ML.iv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:28.380964+00:00
-- url     : https://prove2.me/submissions/a0991eb9-4e47-4665-9b16-774c48b24d3d

import Definitions.hex_33.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_OverIff
import Definitions.hex_84.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PsiOf
import Definitions.hex_83.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_Iv
import Theorems.hex_fb.hex_d9.Thm_UpperTheory_V_ML_psiOf
import Theorems.hex_a3.hex_f8.Thm_UpperTheory_V_ML_recip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.ML
theorem _root_.solution :
    GlobalTheory.Published.PoitouTateDuality → ReciprocityTheory.Gal.UnramifiedOrthogonality → UpperTheory.V.Odd.PsiBound :=
  fun h₁ h₂ => UpperTheory.V.ML.psiOf (UpperTheory.V.ML.recip h₁ h₂)
end UpperTheory.V.ML
