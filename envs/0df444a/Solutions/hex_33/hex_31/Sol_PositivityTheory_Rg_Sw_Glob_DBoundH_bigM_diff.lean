-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DBoundH.bigM_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:45:23.622358+00:00
-- url     : https://prove2.me/submissions/d044ffd2-5ffa-4a43-9603-719ddef41ea5

import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
import Theorems.hex_74.hex_d0.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_const
import Theorems.hex_72.hex_08.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_mul
import Theorems.hex_5f.hex_30.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_aC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
namespace PositivityTheory.Rg.Sw.Glob.DBoundH
theorem _root_.solution (y : GR n) (X : Fin n → ℝ) (S : Set ℂ) : EntD S (fun z => mR y * aC X z) :=
  entD_mul (entD_const _ _) (entD_aC X S)
end PositivityTheory.Rg.Sw.Glob.DBoundH
