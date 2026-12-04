-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FCount.sgnP_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:35:57.274734+00:00
-- url     : https://prove2.me/submissions/458924c6-5ae6-4348-99ed-076fde98779f

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount
open Classical ValuativeRel
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp)
namespace Formalism.L2.SG.Pf.FCount
theorem _root_.solution (p : PlF D) (i j : Fin (D.R.rS + 1)) : sgnP (D := D) p i j ∈ (M p).R := by
  unfold sgnP
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _
  · exact Subring.zero_mem _
end Formalism.L2.SG.Pf.FCount
