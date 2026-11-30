-- Prove2me | solution 1 for GlobalTheory.TruncCoord.truncCoord_padZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:37.47834+00:00
-- url     : https://prove2.me/submissions/75e48044-3704-4a85-840f-75db760271af

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Theorems.hex_cf.hex_ae.Thm_GlobalTheory_TruncCoord_truncCoord_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TruncCoord
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section
namespace GlobalTheory.TruncCoord
theorem _root_.solution {n d : ℕ} (hnd : n ≤ d) (z : Fin n → ℂ) :
    truncCoord n d (padZero n d z) = z := by
  funext k
  have hk : (k : ℕ) < d := lt_of_lt_of_le k.2 hnd
  simp [truncCoord_apply, hk, padZero]
end GlobalTheory.TruncCoord
