-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS.hT_fvec_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:29:51.624933+00:00
-- url     : https://prove2.me/submissions/3527ccb4-bb84-47a7-b17a-b4d33064c21e

import Mathlib
import Definitions.hex_04.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaK
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Theorems.hex_9a.hex_7a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_fvec_last
import Theorems.hex_bf.hex_7d.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_fvec_zero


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
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
open OmP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
theorem _root_.solution {T : E} (A : FlagG S r T) (c a : Fin (r + 1)) :
    S.hT (A.fvec c) (A.fvec a) = if c = Fin.last r ∧ a = Fin.last r then -T else 0 := by
  split_ifs with h
  · rw [h.1, h.2]; exact FsLA.gram_fvec_last A
  · exact FsLA.gram_fvec_zero A c a (by tauto)
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdBetaS
