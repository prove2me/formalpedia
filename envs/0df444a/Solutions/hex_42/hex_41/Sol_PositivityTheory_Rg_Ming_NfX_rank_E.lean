-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.rank_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:23:40.33377+00:00
-- url     : https://prove2.me/submissions/22a98bb9-3a5f-42bc-b811-81bbb3aa3faa

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_f1.hex_93.Thm_PositivityTheory_Rg_Ming_NfX_E_diag
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {k : Type*} [Field k] {a j : ℕ} (hj : j ≤ a) : (E k a a j).rank = j := by
  classical
  rw [E_diag, rank_diagonal]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin j)
  exact
    { toFun := fun i => ⟨i.1, by
        have := i.2
        by_contra hlt
        simp [hlt] at this⟩
      invFun := fun l => ⟨Fin.castLE hj l, by simp [l.2]⟩
      left_inv := fun i => Subtype.ext (Fin.ext rfl)
      right_inv := fun l => Fin.ext rfl }
end PositivityTheory.Rg.Ming.NfX
