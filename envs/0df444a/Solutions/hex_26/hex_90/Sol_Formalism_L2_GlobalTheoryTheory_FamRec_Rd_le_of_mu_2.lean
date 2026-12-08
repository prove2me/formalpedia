-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Rd_le_of_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:12:51.552563+00:00
-- url     : https://prove2.me/submissions/fdf88663-9e26-4abc-9957-26ca8272bbdc

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_2a.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Rd_eq_abs
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_d1.Thm_Formalism_MainNotions_J_ne_bot_of_rank_pos
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hm : D.R.m = m) (hdef : DV.NprimeDef D L) (hfull : D.NuFull)
    (hrk : ∀ u, 0 < (D.div.Nu u).rank) (C : ℝ) (hMu : NprimeMuR L C) (u : D.what₂.Word) :
    (famOf L m A).Rd u ≤ C * L.sc.X'' D.R.n := by
  rw [Rd_eq_abs L m A hm hdef u (hfull u).1 (J.ne_bot_of_rank_pos _ (hrk u))]
  exact hMu u
end Formalism.L2.GlobalTheoryTheory.FamRec
