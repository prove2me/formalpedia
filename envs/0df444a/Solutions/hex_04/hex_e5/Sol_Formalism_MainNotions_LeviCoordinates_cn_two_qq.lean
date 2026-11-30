-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_two_qq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:00:06.096989+00:00
-- url     : https://prove2.me/submissions/cf5ba322-b4a6-44db-8bbc-2baa5167f4c0

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec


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
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (hn : 5 ≤ X.I.n) : 2 * X.qq + 1 ≤ X.I.n := by
  obtain ⟨-, hq2⟩ := X.qq_spec hX
  by_cases h : X.qq ≤ 2
  · omega
  · nlinarith
end Formalism.MainNotions.LeviCoordinates
