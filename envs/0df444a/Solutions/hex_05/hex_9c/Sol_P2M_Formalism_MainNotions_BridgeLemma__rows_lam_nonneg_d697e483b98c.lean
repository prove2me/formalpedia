-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_lam_nonneg_d697e483b98c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:42.612927+00:00
-- url     : https://prove2.me/submissions/ba07a4a5-8958-451a-b55b-92055be1932a

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
import Theorems.hex_df.hex_fa.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_GamD_nonneg_cd677a2d26c6
import Theorems.hex_3a.hex_b6.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_lam_eq_1bac237e7038
import Theorems.hex_7c.hex_40.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_HHZ__cdc6331944e5
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed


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
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (c Ca C2 Ch : ℝ) (q : ℕ) (Z : GramM D) : 0 ≤ rows_lam D large₂ c Ca C2 Ch q Z := by
  rw [rows_lam_eq]
  have h1 := rows_one_le_HHZ' D large₂ c Z
  have h2 := rows_one_le_sizeZ (D := D) large₂.sc.b Ch Z
  have h3 := rows_GamD_nonneg D large₂ Ca C2
  positivity
end Formalism.MainNotions.BridgeLemma₂
