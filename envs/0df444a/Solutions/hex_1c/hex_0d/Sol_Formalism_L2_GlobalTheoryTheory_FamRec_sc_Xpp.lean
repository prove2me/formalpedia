-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.sc_Xpp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:45:09.307253+00:00
-- url     : https://prove2.me/submissions/803567cc-353d-4d72-b069-66008e7cff5e

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_ac.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_a
import Theorems.hex_d2.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_bp
import Theorems.hex_44.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_n
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_b7.hex_9d.Thm_Formalism_MainNotions_Lnk_Mod_s_x


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} (M : Lnk.Mod Fm x) (hx : Fm.x1 < x)
include hx
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (etaB eB : ℝ) :
    (Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n = LChain2.XppH M.e.A (globM M etaB eB) := by
  show (Fm.L x M.i0).sc.a / ((Fm.L x M.i0).sc.b' / ((Fm.L x M.i0).sc.x * ((Fm.D x M.i0).R.n : ℝ))) =
    aTx x eps / (bpTx x eps / (x * (Fintype.card M.e.A : ℝ)))
  rw [sc_a M hx, sc_bp M hx, M.s_x hx, card_n]
end Formalism.L2.GlobalTheoryTheory.FamRec
