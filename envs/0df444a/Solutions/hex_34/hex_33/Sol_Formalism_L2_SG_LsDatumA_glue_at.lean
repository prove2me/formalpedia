-- Prove2me | solution 1 for Formalism.L2.SG.LsDatumA.glue_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:38:12.954943+00:00
-- url     : https://prove2.me/submissions/d724da68-0f37-4e51-a727-ecc6344f4e9f

import Mathlib
import Definitions.hex_73.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MkWEqOfSubMem
import Definitions.hex_29.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumATop
import Theorems.hex_1e.hex_52.Thm_Formalism_L2_SG_LsDatumA_corrIso_holds
import Theorems.hex_4c.hex_e2.Thm_Formalism_L2_SG_LsDatumA_glueBack_of
import Theorems.hex_3d.hex_85.Thm_Formalism_L2_SG_LsDatumA_glueFwd_of
import Theorems.hex_66.hex_6c.Thm_Formalism_L2_SG_LsDatumA_glueInj_of
import Theorems.hex_6c.hex_1f.Thm_Formalism_L2_SG_LsDatumA_glue_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LsDatumA
open Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.LsDatumA
theorem _root_.solution (M : Model F E) (r n : ℕ) (hM : M.OK) (hE : GlueEta M r) (hV : GlueConv M r)
    (hP : GenOfPrim M r n) (hG : GramMM M r n) (hFG : ThFG M r) (hS : ThSpan M r) : Glue M r n :=
  glue_of M r n (glueFwd_of M r n hM (corrIso_holds M r n) hE)
    (glueBack_of M r n hM (corrIso_holds M r n) hE hV hP hG hFG hS) (glueInj_of M r n hM (corrIso_holds M r n))
end Formalism.L2.SG.LsDatumA
