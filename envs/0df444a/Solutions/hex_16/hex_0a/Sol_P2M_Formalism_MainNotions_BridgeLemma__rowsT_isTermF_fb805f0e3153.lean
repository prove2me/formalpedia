-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_isTermF_fb805f0e3153
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:10:39.276352+00:00
-- url     : https://prove2.me/submissions/7618d771-9d0f-46eb-bfb3-68f11b8e2271

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm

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
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
include Y
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (t : D.s.Term u u') (hG : D.s.Gterm t ≠ 0) :
    IsTermF D (X.abelian₂ t) (X.fl t) (X.fl' t) := by
  refine ⟨⟨X.lift' t, X.adm t, ?_⟩, Y.frame_ok t⟩
  rw [← X.G_eq t]
  exact fun h => hG ((map_eq_zero _).1 h)
end Formalism.MainNotions.BridgeLemma₂
