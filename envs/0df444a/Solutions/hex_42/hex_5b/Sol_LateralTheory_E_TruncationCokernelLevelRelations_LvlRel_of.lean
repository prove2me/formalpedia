-- Prove2me | solution 1 for LateralTheory.E.TruncationCokernelLevelRelations.LvlRel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T17:14:36.331058+00:00
-- url     : https://prove2.me/submissions/12b7df02-bd44-4211-8a5c-65334e0cd7ab

import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
import Definitions.hex_aa.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelInjectivity
import Definitions.hex_61.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelIsomorphism
import Definitions.hex_93.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanCokernel
import Theorems.hex_c3.hex_7c.Thm_LateralTheory_E_CechLevelIsoPf_CechLevelIso_of
import Theorems.hex_72.hex_b8.Thm_P2M_LateralTheory_E_LevelsPf_Tp_Levels_of__3a14b85f2716


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut
namespace LateralTheory.E.TruncationCokernelLevelRelations
theorem _root_.solution : LateralTheory.E.FiltrationLevelInjectivity.LvlRel := by
  intro hH q _ i n A Y φ hq P hpush het hlow D d hPD Y' w φ' hpo E e Y'' u φ'' he hs hE hpo' p _ m hm
  have h := LateralTheory.E.LevelsPf.Tp.Levels_of' LateralTheory.E.CechLevelIsoPf.CechLevelIso_of hH q i n φ hq P @hpush @het hlow D d hPD Y' w φ' hpo E e Y'' u φ'' hpo' he hs hE p m hm
  exact ⟨h.2, h.1 (m - 1) (by omega)⟩
end LateralTheory.E.TruncationCokernelLevelRelations
