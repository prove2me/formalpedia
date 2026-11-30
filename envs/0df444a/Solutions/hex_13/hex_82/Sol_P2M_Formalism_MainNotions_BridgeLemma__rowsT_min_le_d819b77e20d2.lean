-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rowsT_min_le_d819b77e20d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:10:42.565228+00:00
-- url     : https://prove2.me/submissions/c64fd68e-106e-48e9-b08c-bd48669ebaee

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {ν T' t G κ K : ℝ} (hν : 0 < ν) (ht : 0 < t) (hG : 0 < G) (hκ : 0 < κ)
    (h1 : K ≤ G * (T' * t)) (h2 : 1 ≤ K * κ) : min 1 (ν * t * G * κ) ≤ min ν T' * t * G * κ := by
  rcases le_total ν T' with h | h
  · rw [min_eq_left h]
    exact min_le_right _ _
  · rw [min_eq_right h]
    have h3 : K * κ ≤ G * (T' * t) * κ := mul_le_mul_of_nonneg_right h1 hκ.le
    calc min 1 (ν * t * G * κ) ≤ 1 := min_le_left _ _
      _ ≤ K * κ := h2
      _ ≤ G * (T' * t) * κ := h3
      _ = T' * t * G * κ := by ring
end Formalism.MainNotions.BridgeLemma₂
