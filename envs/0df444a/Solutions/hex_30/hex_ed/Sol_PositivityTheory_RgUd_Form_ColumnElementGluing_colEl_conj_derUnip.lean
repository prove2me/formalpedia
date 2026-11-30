-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.ColumnElementGluing.colEl_conj_derUnip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:59:22.509976+00:00
-- url     : https://prove2.me/submissions/b6e43ad9-deb5-4873-8df1-16228bb3bb30

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Theorems.hex_97.hex_e8.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_colEl_conj_derUnip__65f404c66f1e
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Glue
namespace PositivityTheory.RgUd.Form.ColumnElementGluing
theorem _root_.solution (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k)
    (u' : derUnip k N (m + 2)) :
    ∃ hm : colEl k m N h x * (u' : GL (Fin N) k) * (colEl k m N h x)⁻¹ ∈ derUnip k N (m + 2),
      lvlChar k ψ N (m + 2) ⟨_, hm⟩ = lvlChar k ψ N (m + 2) u' := by
  exact Glue.colEl_conj_derUnip' ψ h x u'
end PositivityTheory.RgUd.Form.ColumnElementGluing
