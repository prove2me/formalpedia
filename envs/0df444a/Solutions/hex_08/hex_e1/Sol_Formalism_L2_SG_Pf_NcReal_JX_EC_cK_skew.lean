-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.EC.cK_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:20:49.886485+00:00
-- url     : https://prove2.me/submissions/98997665-2879-4800-a93f-b5544f907177

import Definitions.hex_57.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXEC
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_c5.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfA
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN adjH adjH_apply dg)
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX.EC
theorem _root_.solution (x : CI k r → ℂ) (s : Fin r → ℝ) (a b : Fin r) : cK x s a b + star (cK x s b a) = 0 := by
  unfold cK
  rcases lt_trichotomy a b with h | h | h
  · rw [dif_pos h, dif_neg (not_lt.2 h.le), dif_pos h, star_neg, star_star, add_neg_cancel]
  · subst h
    rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _), star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  · rw [dif_neg (not_lt.2 h.le), dif_pos h, dif_pos h, neg_add_cancel]
end Formalism.L2.SG.Pf.NcReal.JX.EC
