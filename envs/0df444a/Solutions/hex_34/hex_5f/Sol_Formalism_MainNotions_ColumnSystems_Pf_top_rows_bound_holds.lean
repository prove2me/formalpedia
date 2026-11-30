-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.top_rows_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:06:25.559184+00:00
-- url     : https://prove2.me/submissions/5409d72a-73d9-435c-b43a-741b8c535c57

import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_30.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_AiAddMulLeA0
import Theorems.hex_5e.hex_6b.Thm_Formalism_MainNotions_ColumnSystems_Pf_partial_width_le_cap
import Theorems.hex_9c.hex_29.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_explicit
import Theorems.hex_e5.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_std_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : LeadingRowsBeyondThreshold :=
  TransportedAlt.of_explicit (fun _ => 1) (fun _ _ => 1) (fun Cc _ CE1 CE2 _ => T2 CE1 CE2 Cc 1)
    fun _ _ _ _ _ _ _ _ _ _ hCc hC0 _ h1 h2 _ _ _ _ _ _ _ _ _ t1 t2 t3 t4 t5 => by
      intro X _ hD hI hc j b hK i hi
      have hs := std_of hCc hC0 h1 h2 le_rfl t1 t2 t3 t4 t5 hD hI hc
      exact ⟨partial_width_le_cap le_rfl hs j b hK i hi i.val (by omega), partial_width_le_cap le_rfl hs j b hK i hi (i.val + 1) le_rfl⟩
end Formalism.MainNotions.ColumnSystems.Pf
