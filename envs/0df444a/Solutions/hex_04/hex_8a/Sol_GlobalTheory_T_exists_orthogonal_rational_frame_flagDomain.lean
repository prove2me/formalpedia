-- Prove2me | solution 1 for GlobalTheory.T.exists_orthogonal_rational_frame_flagDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:51.131757+00:00
-- url     : https://prove2.me/submissions/19bfa1ab-2825-4584-b401-92f620d15ee0

import Mathlib
import Definitions.hex_2f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalRationalFrameFlagDomain
import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_48.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImEmbHermSelf
import Definitions.hex_28.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalRationalFrameFlagDomainStatement
import Theorems.hex_01.hex_6b.Thm_GlobalTheory_OrthoFrame_GramSchmidt_exists_ortho_frm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) (u : Fin r → Fin r → E), GlobalTheory.OrthoFrame.frm X.Ψ u ∈ X.dom → ∃ v : Fin r → Fin r → E, (∀ j k, j ≠ k → ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm (v j) (v k) = 0) ∧ GlobalTheory.OrthoFrame.frm X.Ψ v ∈ X.dom := by
  first | exact @GlobalTheory.OrthoFrame.GramSchmidt.exists_ortho_frm | exact GlobalTheory.OrthoFrame.GramSchmidt.exists_ortho_frm | (intros; apply GlobalTheory.OrthoFrame.GramSchmidt.exists_ortho_frm <;> assumption)
end _root_.GlobalTheory.T
