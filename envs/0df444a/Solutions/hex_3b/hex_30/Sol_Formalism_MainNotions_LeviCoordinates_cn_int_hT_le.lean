-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_int_hT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:52.917114+00:00
-- url     : https://prove2.me/submissions/687ec869-25b7-436a-95fb-ae602e7dc9ab

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_1f.hex_8d.Thm_Formalism_MainNotions_LeviCoordinates_cn_int_tau
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (f n0 j : ℕ) (hf : 1 ≤ f) (hj : 1 ≤ j) (hn : 1 ≤ n0) : ∫ s, cn_hT f n0 j s ≤ 1 := by
  have h := (cn_int_tau f j n0 hf hj hn).2
  unfold cn_hT
  rw [h]
  have h1 : ((1 : ℝ) / 2) ^ (2 * j * n0 * f) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) ≤ n0 := by exact_mod_cast hn
  rw [div_le_one (by linarith)]
  linarith
end Formalism.MainNotions.LeviCoordinates
