-- Prove2me | solution 1 for LateralTheory.E.BaseAICPf.BaseLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:21.085195+00:00
-- url     : https://prove2.me/submissions/3d5ce629-35aa-4ce4-a245-44c609e794d7

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_bd.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_AICOpenPf
import Definitions.hex_dd.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure_AicLoc
import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Theorems.hex_bf.hex_53.Thm_LateralTheory_E_BaseAICPf_Loc_aic_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial LateralTheory.E.t_E2Cut LateralTheory.E.AICOpenPf
open LateralTheory LateralTheory.E LateralTheory.E.BaseAICPf
namespace LateralTheory.E.BaseAICPf
theorem _root_.solution (h : BaseLocLoc) : BaseLoc := by
  intro Z S c _ _ _ hZ hS x W y hy
  obtain ⟨U, hyU, hUW, V, hV, hne, f, M, hM⟩ := h c hZ hS x W y hy
  letI := f.toAlgebra
  exact ⟨U, hyU, hUW, LateralTheory.E.BaseAICPf.Loc.aic_loc M (hZ.2 V hV hne)⟩
end LateralTheory.E.BaseAICPf
