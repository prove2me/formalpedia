-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.lm_zhatOM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:03:53.582684+00:00
-- url     : https://prove2.me/submissions/eee44bd3-4acb-44ed-b729-a37b8c57d113

import Mathlib
import Definitions.hex_2d.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrame
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Theorems.hex_f4.hex_3f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_lm_diag_right
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_zhatOM_one_eq
import Theorems.hex_9d.hex_ae.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_zhatOM_eq_mul
import Theorems.hex_5f.hex_0b.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_zhatOM_eq_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
theorem _root_.solution {r : ℕ} (X : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (l : ℕ) :
    leadMinorE (ZhatOM X) l = leadMinorE X l * leadMinorE (ZhatOM (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) E)) l := by
  rw [zhatOM_eq_mul X]
  refine lm_diag_right X _ (fun c b hcb => ?_) l
  rw [zhatOM_one_eq, Matrix.diagonal_apply_ne _ hcb]
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
