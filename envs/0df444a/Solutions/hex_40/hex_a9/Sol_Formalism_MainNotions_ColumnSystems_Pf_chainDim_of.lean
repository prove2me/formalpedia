-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.chainDim_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:27.905144+00:00
-- url     : https://prove2.me/submissions/6dca060c-76cf-45e9-80b9-48e1f04981cc

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim
import Theorems.hex_f3.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_finrank_Pol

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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hY : DimYAt) : ChainDimAt := by
  intro N r _ LL
  have h := hY 5 ℤ_[5] dvr5 N r LL 0 Fin.elim0 Fin.elim0 (fun k => k.elim0)
  rw [← h]
  unfold Yjt chPol
  rw [iInf_of_empty, inf_top_eq, finrank_Pol _ N r (NeZero.pos r) LL.deg, Nat.cast_prod]
end Formalism.MainNotions.ColumnSystems.Pf
