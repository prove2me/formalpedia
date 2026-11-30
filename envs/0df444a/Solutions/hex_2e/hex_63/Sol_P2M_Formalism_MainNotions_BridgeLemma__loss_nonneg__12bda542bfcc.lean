-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__loss_nonneg__12bda542bfcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:18:55.032635+00:00
-- url     : https://prove2.me/submissions/cdcf1213-232e-49a0-b20a-a1c5e97e0cfa

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_1d.hex_51.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_foldr_max_5617c134365a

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
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {b : ℝ} (hb : 0 ≤ b) (C : ℝ) (m : ℕ) {k r : ℕ} (z z' : Fin (2 * r + k + 1) → ℂ)
    (γ : MatKR k r) (p : Point ℂ (r + 1)) : 0 ≤ lossP b C m z z' γ p := by
  unfold lossP
  apply Real.rpow_nonneg
  apply mul_nonneg (Real.rpow_nonneg hb _)
  exact le_trans zero_le_one (rows_foldr_max _)
end Formalism.MainNotions.BridgeLemma₂
