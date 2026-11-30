-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.firstKernelRemainder_of_levelRestriction_of_linPtW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:57:20.572898+00:00
-- url     : https://prove2.me/submissions/66003a7b-a136-4fd4-a758-c516cceeddf3

import Definitions.hex_b3.hex_8c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawAlt
import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Definitions.hex_40.hex_0c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstKernelRemainderOfLevelRestrictionOfLinPtW
import Theorems.hex_05.hex_86.Thm_Formalism_MainNotions_Ext_coefWf_phAt
import Theorems.hex_f0.hex_7b.Thm_Formalism_MainNotions_Ext_coefWf_sum
import Theorems.hex_08.hex_e5.Thm_Formalism_MainNotions_Ext_ptW_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.GL3r7 Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (HK : LevelRestrictionOfGroupLaw) (HL : LinPtW) (D : D7) : StatementFirstKernelRemainder D := by
  intro hph ha he hSD hPD p _ cc δ g hA h5 hI hW κ ι ι' _ _ _ b b' b'' hb hb' hb'' hd ho1 ho2
  have hOk : g.Ok := hA.2.2.2.2
  have hP : CoefWf g.ph := hph p cc δ g hA h5 hI hW
  have hF := (ha p cc δ g hA).2 hW
  have hmem : ∀ (e : (ι ⊕ ι) ⊕ ι') (k : κ), Sum.elim (Sum.elim b b') b'' e k ∈ OKp D g.lam := by
    rintro ((e | e) | e) k
    · exact hb e k
    · exact hb' e k
    · exact hb'' e k
  refine ⟨?_, ?_⟩
  · exact coefWf_sum _ _ fun k _ => coefWf_phAt g hP
      (HL p g hOk hF _ _ (fun e => he p cc δ g hA h5 hI hW _ (hmem e k)) _ _ fun e => ptW_X e)
  · exact HK p g (OKp D g.lam) hOk
      (fun κ ι ι' _ _ _ a a' h1 h2 => (hSD p cc δ g hA h5 hI hW κ ι ι' a a' h1 h2).2.1)
      (fun κ ι _ _ c c' h1 h2 h3 => (hPD p cc δ g hA h5 hI hW κ ι c c' h1 h2 h3).2)
      κ ι ι' b b' b'' hb hb' hb'' hd ho1 ho2
end Formalism.MainNotions.Ext.CutA
