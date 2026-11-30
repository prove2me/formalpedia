-- Prove2me | solution 1 for Formalism.MainNotions.tprod_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:49.358292+00:00
-- url     : https://prove2.me/submissions/a0b50a9c-ebcb-49b5-92ec-789b47c20db5

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Theorems.hex_fe.hex_9c.Thm_Formalism_MainNotions_tprod_of_27
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
theorem _root_.solution (D : D7) (h : LocalBesselAndTopKernel.projection_sandwich_lattice D) {δ : ℝ} (hδ : epsT D ≤ δ) (w : D.what₂.Word) :
    |D.what₂.Dstar / (D.duS w : ℝ) - ∏ τ, (Formalism.MainNotions.S.Tcrit D w τ / Formalism.MainNotions.S.Tr D w) ^ D.R.k| ≤
      δ * ∏ τ, (Formalism.MainNotions.S.Tcrit D w τ / Formalism.MainNotions.S.Tr D w) ^ D.R.k := by
  refine le_trans (tprod_of_27 D h w) (mul_le_mul_of_nonneg_right hδ ?_)
  have hDs : 0 < D.what₂.Dstar := by rw [← D.Dstar_eq w]; exact (D.mem w).A.Dstar_pos
  have hQ : 0 ≤ D.what₂.Dstar / (D.duS w : ℝ) := div_nonneg hDs.le (Nat.cast_nonneg _)
  have h2 := (h w).2
  by_contra hn
  have hn' := not_le.1 hn
  have := mul_neg_of_pos_of_neg (Real.exp_pos ((D.R.f : ℝ) * (2 : ℝ) ^ ((3 : ℝ) - D.R.k))) hn'
  linarith
end Formalism.MainNotions
