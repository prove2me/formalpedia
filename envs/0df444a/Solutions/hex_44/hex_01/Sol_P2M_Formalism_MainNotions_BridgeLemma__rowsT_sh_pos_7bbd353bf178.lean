-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_sh_pos_7bbd353bf178
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:34:13.678627+00:00
-- url     : https://prove2.me/submissions/09237171-2b9b-47be-a5a4-a60f848d632a

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_79.hex_c8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_sh_eq_1edfdd1988e4
import Theorems.hex_6b.hex_b9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_zero_iff_df68f1f94101
import Theorems.hex_c1.hex_a1.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_shV_pos_ebc5bba62c63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open NumberField
variable {D : D7}
variable {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hrd : 0 < D.host.rdE) (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t)
    (hD : Dr (X.fl t) (X.fl' t) ≠ 0) (τ : D.what₂.Tau) :
    0 < Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) := by
  have hDm : DminN (Y.W τ).z (Y.W τ).z' (Y.γ t τ) D.R.rS ≠ 0 :=
    fun h0 => hD ((rows_Dr_zero_iff Y hrd t τ).mp h0)
  rw [← rows_sh_eq Y hrd t τ]
  exact rowsT_shV_pos Y hrd t hG hrel τ hDm
end Formalism.MainNotions.BridgeLemma₂
