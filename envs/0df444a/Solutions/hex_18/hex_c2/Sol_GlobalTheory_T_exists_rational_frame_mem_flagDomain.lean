-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_frame_mem_flagDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:47:01.336042+00:00
-- url     : https://prove2.me/submissions/1bdd24de-80c1-4640-a463-740128243d3a

import Mathlib
import Definitions.hex_46.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameMemFlagDomain
import Mathlib
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_48.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImEmbHermSelf
import Definitions.hex_cd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalFrameMemFlagDomainStatement
import Theorems.hex_df.hex_09.Thm_GlobalTheory_OrthoFrame_exists_frm_mem_dom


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r), ∃ u : Fin r → Fin r → E, GlobalTheory.OrthoFrame.frm X.Ψ u ∈ X.dom := by
  first | exact @GlobalTheory.OrthoFrame.exists_frm_mem_dom | exact GlobalTheory.OrthoFrame.exists_frm_mem_dom | (intros; apply GlobalTheory.OrthoFrame.exists_frm_mem_dom <;> assumption)
end _root_.GlobalTheory.T
