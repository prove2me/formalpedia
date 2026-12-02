-- Prove2me | solution 1 for LateralTheory.E.LevelsPf.Tp.CechLevel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:49:55.499502+00:00
-- url     : https://prove2.me/submissions/cf4bd3a1-2ec3-48e5-8c01-f6d281a9c1de

import Definitions.hex_75.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration
import Definitions.hex_53.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_CechLevelIso
import Theorems.hex_f6.hex_cf.Thm_LateralTheory_E_LevelsPf_Tp_tp_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.TruncCokPf Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LevelsPf LateralTheory.E.LevelsPf.Tp
namespace LateralTheory.E.LevelsPf.Tp
theorem _root_.solution (h : CechLevelIso) : LateralTheory.E.LevelsPf.CechLevel := by
  intro p D E Y' Y'' e φ' u φ'' hpo
  exact ⟨(tp e p).1, pushout φ' (tp e p).2, (tp e p).2, pushout.inl _ _, pushout.inr _ _, IsPushout.of_hasPushout _ _,
    fun d P hP hD hE => tp_mem d e P hP hD hE p, h p e φ' u φ'' hpo⟩
end LateralTheory.E.LevelsPf.Tp
